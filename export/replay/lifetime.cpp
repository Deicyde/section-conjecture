// Produce deletion suggestions for the streaming Lean checker. Every row
// still goes through LeanExport's original parser. Nothing here is trusted
// to construct a term, introduce a declaration, or verify a proof.
#define SLICE
#include "archive.cpp"
#include <simdjson.h>
#include <memory>
#include <fstream>
using simdjson::dom::element;
using Time=uint16_t;
static U id(element e){L n=e.get_uint64().value();require(n<UINT32_MAX,"node id");return U(n);}
struct Part {
  U rows=0,first=0,end=0,lo=UINT32_MAX,hi=1;
  vector<U> saveE,eraseE,saveN,eraseN,drop;
};
struct Bits {
  vector<L> data;
  void init(U n){data.resize((L(n)+63)/64);}
  bool has(U i)const{return (data.at(i>>6)>>(i&63))&1;}
  void mark(U i){data.at(i>>6)|=L(1)<<(i&63);}
};
struct Entry {Archive *file;Block b;};
struct Tracker {
  vector<unique_ptr<Archive>> files;
  vector<Entry> blocks;
  vector<Part> parts;
  vector<Time> lastN,lastD;
  unique_ptr<Time,decltype(&free)> lastE{nullptr,free};
  U cap,sz;
  Time now,forever;
  Bits seenE,seenD;
  simdjson::dom::parser parser;
  vector<U> offsets;
  U decls=0;
  string s;
  // Traverse in reverse topological order. The parser needs each node
  // through its last direct reference. The kernel may use a constant
  // via any ancestor expression much later, so propagate that too.
  void name(U n,Time t){
    if(!n)return;
    lastN.at(n)=max(lastN.at(n),t);
  }
  void n(element x){name(id(x),now);}
  void use(element x,Time t){
    U z=id(x);
    n(x);
    lastD.at(z)=max(lastD.at(z),t);
  }
  void expr(U i,Time t){
    require(i<cap,"expression outside archive");
    if(!seenE.has(i)){
      seenE.mark(i);
      if(i<parts.at(now).first)parts.at(now).eraseE.push_back(i);
    }
    lastE.get()[i]=max(lastE.get()[i],t);
  }
  void node(string_view k,element d,Time t) {
    if(k=="const")use(d["name"],t);
    else if(k=="app"){expr(id(d["arg"]),t);expr(id(d["fn"]),t);}
    else if(k=="forallE"||k=="lam"||k=="letE"){
      n(d["name"]);expr(id(d["type"]),t);expr(id(d["body"]),t);
      if(k=="letE")expr(id(d["value"]),t);
    }else if(k=="proj"){use(d["typeName"],t);expr(id(d["struct"]),t);}
    else require(k=="bvar"||k=="strVal"||k=="natVal"||k=="sort","unknown expression");
  }
  void member(string_view kind,element d) {
    U z=id(d["name"]);
    require(!seenD.has(z),"repeated declaration");seenD.mark(z);++decls;
    Time t=(kind=="thm"||kind=="def") && parts.at(now).first>=2000000 ?
      max(now,lastD.at(z)) : forever;
    if(t<forever)parts.at(t).drop.push_back(z);
    name(z,t);
    expr(id(d["type"]),t);
    for(auto p:d["levelParams"].get_array().value())n(p);
    if(kind=="thm")expr(id(d["value"]),now);
    if(kind=="def"||kind=="opaque")expr(id(d["value"]),t);
    for(auto f:d.get_object().value()){
      if(f.key=="all"||f.key=="ctors")for(auto v:f.value.get_array().value())n(v);
      if(f.key=="induct")n(f.value);
    }
    if(kind=="recs")for(auto r:d["rules"].get_array().value()){
      n(r["ctor"]);expr(id(r["rhs"]),t);
    }
  }
  void parse(U i,U isExpr,Time t){
    auto row=parser.parse(s).get_object().value();
    auto it=row.begin();require(it!=row.end(),"empty row");
    auto [tag,d]=*it;
    if(row.size()==1){
      if(tag=="meta")return;
      require(!isExpr,"unexpected declaration");
      if(tag=="inductive"){
        for(auto f:d.get_object().value())
          for(auto m:f.value.get_array().value())member(f.key,m);
      }else{
        require(tag=="thm"||tag=="def"||tag=="quot"||tag=="opaque"||tag=="axiom","unknown declaration");
        member(tag,d);
      }
      return;
    }
    require(row.size()==2,"row arity");
    auto [k,x]=*++it;
    if(tag=="ie"||tag=="il"||tag=="in"){swap(tag,k);swap(d,x);}
    U a=id(x);
    if(k=="ie"){
      require(isExpr&&a==i,"nonconsecutive expression");node(tag,d,t);
    }else if(k=="in"){
      auto &p=parts.at(now);
      p.lo=min(p.lo,a);p.hi=max(p.hi,a+1);
      if(lastN.at(a)>now){
        p.saveN.push_back(a);
        if(lastN[a]<forever)parts.at(lastN[a]).eraseN.push_back(a);
      }
      n(d["pre"]);
    }else{
      require(k=="il","unknown row");
      if(tag=="param")n(d);
    }
  }
  void scan(Entry &r,U limit){
    auto &b=r.b;
    r.file->load(b);
    auto &buf=r.file->buf;
    const char *start=buf.data(),*end=start+buf.size(),*p=start;
    offsets.clear();
    U i=b.start;
    for(U j=0;j<b.rows;++j){
      require(p<end,"no tag");offsets.push_back(p-start);
      U tag=(unsigned char)*p++;i+=tag!=0;
      if(tag==0||tag==12){
        U len=get(p,end);require(end-p>=len,"truncated row");p+=len;
      }else if(tag<4){get(p,end);if(tag==1)get(p,end);}
      else if(tag<12){get(p,end);get(p,end);get(p,end);}
      else require(tag>=16&&tag<224,"unknown tag");
    }
    require(p==end&&i==limit,"expression count");
    for(U j=b.rows;j-->0;){
      p=start+offsets[j];U tag=(unsigned char)*p++;
      i-=tag!=0;
      Time t=now;
      if(tag)t=max(now,lastE.get()[i]);
      if(tag==0||tag==12){
        U len=get(p,end);s.assign(p,len);parse(i,tag,t);
      }else if(tag>=4&&tag<12){
        expr(i-get(p,end),t);name(get(p,end),now);expr(i-get(p,end),t);
      }else if(tag<4){
        expr(i-(tag==2?1:get(p,end)),t);
        expr(i-(tag==3?1:get(p,end)),t);
      }else{
        expr(i-(tag-16)/26,t);expr(i-(tag-16)%26,t);
      }
    }
    require(i==b.start,"position mismatch");
  }
  void add(const string &stem){
    files.push_back(make_unique<Archive>(stem));
    auto *f=files.back().get();
    for(auto b:f->blocks)blocks.push_back({f,b});
  }
  void prepare(U width,U expected,U lastName,const string &roots) {
    cap=expected;
    require(!blocks.empty()&&blocks[0].b.start==0&&width>0,"bad archive");
    sz=(blocks.size()+width-1)/width;
    require(sz<65535,"too many parts");
    forever=Time(sz);parts.resize(sz);seenE.init(cap);
    lastE.reset((Time*)calloc(cap,sizeof(Time)));require(lastE.get(),"allocation");
    lastD.resize(lastName+1);lastN.resize(lastName+1);seenD.init(lastName+1);
    ifstream src(roots);U z;vector<U> targets;
    while(src>>z){lastD.at(z)=forever;targets.push_back(z);}
    require(src.eof()&&!targets.empty(),"missing roots");
    U start=cap;
    for(U c=sz;c-->0;){
      now=c;auto &q=parts[c];
      q.end=start;q.first=blocks[c*width].b.start;
      for(U i=q.first;i<q.end;++i)if(seenE.has(i))q.saveE.push_back(i);
      for(U b=min(U(blocks.size()),(c+1)*width);b-->c*width;){
        q.rows+=blocks[b].b.rows;
        scan(blocks[b],start);start=blocks[b].b.start;
      }
      if(c%25==0)cerr<<"Part "<<c<<" of "<<sz<<", "<<decls<<" declarations visited\n";
    }
    for(auto i:targets)require(seenD.has(i),"target absent");
    for(U j=1;j<=lastName;++j)if(lastD[j])require(seenD.has(j),"undefined constant");
  }
  void save(const string &path){
    FILE *out=fopen(path.c_str(),"wbx");require(out,"GC plan exists or cannot be created");
    auto num=[&](U x){writeFile(out,&x,4);};
    auto ints=[&](vector<U> &v){
      sort(v.begin(),v.end());num(v.size());
      if(v.size())writeFile(out,v.data(),4*v.size());
    };
    num(sz);num(decls);
    U a=1,peakE=0,peakN=0,e=0,n=0;
    for(auto &q:parts){
      if(q.lo==UINT32_MAX)q.lo=q.hi=a;
      require(q.lo==a,"name sequence");a=q.hi;
      for(auto x:{q.rows,q.first,q.end,q.lo,q.hi})num(x);
      ints(q.saveE);ints(q.eraseE);ints(q.saveN);ints(q.eraseN);ints(q.drop);
      peakE=max(peakE,e+q.end-q.first);peakN=max(peakN,n+q.hi-q.lo);
      e+=q.saveE.size()-q.eraseE.size();n+=q.saveN.size()-q.eraseN.size();
    }
    require(!e&&fclose(out)==0,"stale expressions or write failed");
    cerr<<"Total declarations "<<decls<<". Peak parser entries "<<peakE<<" expr, "<<peakN<<" name\n";
  }
};
int main(int argc,char **argv){
  try{
    require(argc>=7,"usage: lifetime WIDTH EXPR_COUNT LAST_NAME roots.txt out.plan archive [suffix ...]");
    Tracker t;
    for(int i=6;i<argc;++i)t.add(argv[i]);
    t.prepare(stoul(argv[1]),stoul(argv[2]),stoul(argv[3]),argv[4]);
    t.save(argv[5]);return 0;
  }catch(const exception &e){cerr<<e.what()<<'\n';return 1;}
}
