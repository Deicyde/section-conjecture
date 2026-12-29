// Extract complete proof terms from a Lean 4 export, with sparse indices.
// Every emitted row is taken unchanged from the input. Run a stock kernel
// on the result. This program only traces dependencies, it does not check them.
#define SLICE
#include "archive.cpp"
#include <simdjson.h>
#include <fstream>
#include <memory>
using simdjson::dom::element;
static U id(element e) {
  L x=e.get_uint64().value();require(x<UINT32_MAX,"large id");return U(x);
}
struct Bits {
  vector<L> flags;
  U count=0;
  explicit Bits(U n):flags((L(n)+63)/64){}
  bool has(U x) const {return (flags.at(x>>6)>>(x&63))&1;}
  void mark(U x) {
    L mask=L(1)<<(x&63);
    auto &w=flags.at(x>>6);
    if(!(w&mask)) {w|=mask;++count;}
  }
};
struct Tracer {
  // The pinned solution and suffix fit in the indicated address spaces.
  Bits expr{1800000000},level{100000},names{24000000},wanted{24000000},found{24000000};
  Bits groups{3000000}, resolved{1800000000};
  simdjson::dom::parser parser;
  U axioms=0,pass=0,pending=0;
  vector<U> offsets;
  string s;
  void dep(U x){wanted.mark(x);names.mark(x);}
  void name(element a){names.mark(id(a));}
  void e(element a){expr.mark(id(a));}
  void l(element a){level.mark(id(a));}
  void exprNode(string_view k,element d) {
    if(k=="sort") l(d);
    else if(k=="const") {
      dep(id(d["name"]));
      for(auto v:d["us"].get_array().value())l(v);
    } else if(k=="app"){e(d["arg"]);e(d["fn"]);}
    else if(k=="forallE"||k=="lam"||k=="letE"){
      name(d["name"]);e(d["type"]);e(d["body"]);
      if(k=="letE")e(d["value"]);
    } else if(k=="proj"){dep(id(d["typeName"]));e(d["struct"]);}
    else require(k=="bvar"||k=="strVal"||k=="natVal","unknown expression");
  }
  void member(string_view kind,element d) {
    U n=id(d["name"]);
    if(!found.has(n)&&kind=="axiom"){++axioms;cerr<<"Retained axiom at "<<n<<'\n';}
    found.mark(n);name(d["name"]);e(d["type"]);
    for(auto p:d["levelParams"].get_array().value())name(p);
    if(kind=="thm"||kind=="def"||kind=="opaque")e(d["value"]);
    for(auto f:d.get_object().value()){
      if(f.key=="all"||f.key=="ctors") for(auto v:f.value.get_array().value())name(v);
    }
    if(kind=="ctors")name(d["induct"]);
    if(kind=="recs")for(auto r:d["rules"].get_array().value()){name(r["ctor"]);e(r["rhs"]);}
  }
  U group=0;
  bool parse(const string &line,U i,bool isExpr) {
    auto row=parser.parse(line).get_object().value();
    auto it=row.begin();
    require(it!=row.end(),"empty object");
    auto [tag,d]=*it;
    if(row.size()==1){
      if(tag=="meta") return true;
      require(!isExpr,"bad declaration");
      U g=group++;
      if(groups.has(g))return false;
      if(tag=="inductive") {
        bool any=false;
        for(auto f:d.get_object().value())
          for(auto m:f.value.get_array().value())any|=wanted.has(id(m["name"]));
        if(!any)return false;
        for(auto f:d.get_object().value())
          for(auto m:f.value.get_array().value())member(f.key,m);
      } else {
        require(tag=="def"||tag=="thm"||tag=="opaque"||tag=="quot"||tag=="axiom","unknown group");
        if(!wanted.has(id(d["name"])))return false;
        member(tag,d);
      }
      groups.mark(g);
      return true;
    }
    require(row.size()==2,"record arity");
    auto [k,x]=*++it;
    if(tag=="ie"||tag=="il"||tag=="in"){swap(tag,k);swap(d,x);}
    U idx=id(x);
    if(k=="ie"){
      require(isExpr&&idx==i,"expression out of order");
      if(!expr.has(i))return false;
      exprNode(tag,d);
    } else if(k=="in"){
      if(!names.has(idx))return false;
      require(tag=="str"||tag=="num","bad name");
      name(d["pre"]);
    } else {
      require(k=="il","bad key");
      if(!level.has(idx))return false;
      if(tag=="succ")l(d);
      else if(tag=="param")name(d);
      else {
        require(tag=="imax"||tag=="max","bad universe");
        for(auto v:d.get_array().value())l(v);
      }
    }
    return true;
  }
  void traceBlock(Archive &file,const Block &b,U base,Bits &keep) {
    file.load(b);
    const char *start=file.buf.data(),*end=start+file.buf.size(),*p=start;
    offsets.clear();U i=b.start;
    for(U j=0;j<b.rows;j++) {
      require(p<end,"missing tag");offsets.push_back(p-start);
      U tag=(unsigned char)*p++;
      i+=tag!=0;
      if(tag==0||tag==12) {
        U length=get(p,end);require(end-p>=length,"short row");p+=length;
      } else if(tag<4){
        get(p,end);if(tag==1)get(p,end);
      } else if(tag<12){get(p,end);get(p,end);get(p,end);}
      else require(tag>=16&&tag<224,"bad tag");
    }
    require(p==end,"trailing block data");
    for(U j=b.rows;j-->0;) {
      p=start+offsets[j];U tag=(unsigned char)*p++;
      i-=tag!=0;
      // The archive uses the ordinal i only for compact rows. After
      // an index gap encodeLine stores expressions verbatim (tag 12).
      // An explicit id can then be larger than the last ordinal.
      if(tag && keep.has(base+j))continue;
      U index=i;
      if(tag==0||tag==12) {
        U n=get(p,end);
        if(tag==12) {
          constexpr string_view key=R"("ie":)";
          auto at=string_view(p,n).find(key);
          require(at!=string_view::npos,"missing expression id");
          const char *q=p+at+key.size();
          require(parseN(q,p+n,index),"bad expression id");
          if(!expr.has(index))continue;
        }
        s.assign(p,n);
        if(!parse(s,index,tag!=0))continue;
      } else if(!expr.has(i))continue;
      else if(tag>=4&&tag<12){
        expr.mark(i-get(p,end));names.mark(get(p,end));expr.mark(i-get(p,end));
      } else if(tag<4){
        expr.mark(i-(tag==2?1:get(p,end)));
        expr.mark(i-(tag==3?1:get(p,end)));
      } else {
        expr.mark(i-(tag-16)/26);expr.mark(i-(tag-16)%26);
      }
      if(tag){
        require(!resolved.has(index),"duplicate selected expression id");
        resolved.mark(index);
      }
      keep.mark(base+j);
    }
    require(i==b.start,"position mismatch");
  }
  void emit(Archive &file,U &pos,const Bits &keep) {
    for(auto &b:file.blocks) {
      file.load(b);
      const char *p=file.buf.data(),*end=p+file.buf.size();U i=b.start;
      for(U j=0;j<b.rows;j++){
        i+=file.read(p,end,i,s)!=0;
        if(keep.has(pos++))cout<<s<<'\n';
      }
      require(p==end&&cout.good(),"output failed");
    }
  }
  void run(vector<unique_ptr<Archive>> &files,bool stats) {
    U n=0;
    for(auto &f:files)for(auto &b:f->blocks)n+=b.rows;
    Bits keep(n);
    // Several references to inductive constants may use expressions
    // first emitted inside the definition of the inductive itself.
    // Repeat until all constant references have an actual declaration.
    for(;;){
      U before=found.count;
      group=0;U base=n;++pass;
      for(auto f=files.rbegin();f!=files.rend();++f) {
        auto &blocks=(*f)->blocks;
        for(auto b=blocks.rbegin();b!=blocks.rend();++b){
          base-=b->rows;traceBlock(**f,*b,base,keep);
        }
      }
      pending=0;
      for(U i=0;i<wanted.flags.size();i++)
        pending+=__builtin_popcountll(wanted.flags[i]&~found.flags[i]);
      cerr<<"Pass "<<pass<<": "<<groups.count<<" of "<<group<<" groups, "<<expr.count
          <<" expressions, "<<pending<<" missing, "<<keep.count<<" rows\n";
      if(!pending){
        require(resolved.count==expr.count,"missing expression records");
        break;
      }
      require(found.count>before,"unresolved declarations");
    }
    cerr<<"Axioms: "<<axioms<<"\n";
    if(stats)return;
    U k=0;
    for(auto &f:files)emit(*f,k,keep);
    require(k==n,"size changed");
  }
};
int main(int argc,char **argv) {
  try{
    ios::sync_with_stdio(false);cin.tie(nullptr);
    bool stats=argc>1&&string(argv[1])=="--stats";
    if(stats){++argv;--argc;}
    require(argc>=3,"usage: slice [--stats] names.txt archive [suffix ...]");
    Tracer t;ifstream input(argv[1]);
    U n;while(input>>n)t.dep(n);
    require(input.eof()&&t.wanted.count,"root indices required");
    vector<unique_ptr<Archive>> files;
    for(int i=2;i<argc;i++)files.push_back(make_unique<Archive>(argv[i]));
    t.run(files,stats);
    return 0;
  }catch(const exception &e){cerr<<e.what()<<'\n';return 1;}
}
