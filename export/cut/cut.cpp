// Check the literal inclusion and freshness that allow the two kernel
// results to be composed. This is an export audit, not a Lean kernel.
#define SLICE
#include "archive.cpp"
#include <openssl/evp.h>
#include <simdjson.h>
#include <fstream>
#include <map>
#include <set>
using simdjson::dom::element;
static constexpr U MAX_N = 20514150;
static constexpr U LAW = 18506675;

struct Digest {
  EVP_MD_CTX *ctx = EVP_MD_CTX_new();
  string buf;
  Digest() {
    require(ctx && EVP_DigestInit_ex(ctx, EVP_sha256(), nullptr) == 1,"digest setup");
  }
  Digest(const Digest &) = delete;
  ~Digest(){EVP_MD_CTX_free(ctx);}
  void flush(){
    require(EVP_DigestUpdate(ctx,buf.data(),buf.size())==1,"digest update");
    buf.clear();
  }
  void line(const string &s){
    buf.append(s).push_back('\n');
    if (buf.size() >= (4U<<20)) flush();
  }
  string hex(){
    flush();
    EVP_MD_CTX *copy=EVP_MD_CTX_new();
    require(copy && EVP_MD_CTX_copy_ex(copy,ctx)==1,"digest copy");
    unsigned char bytes[EVP_MAX_MD_SIZE];
    unsigned int n;
    require(EVP_DigestFinal_ex(copy,bytes,&n)==1 && n==32,"digest finish");
    EVP_MD_CTX_free(copy);
    string out;
    for(size_t i=0;i<n;i++){
      char a[3];snprintf(a,3,"%02x",unsigned(bytes[i]));out+=a;
    }
    return out;
  }
};

static U id(element x){
  auto n=x.get_uint64().value();
  require(n<UINT32_MAX,"large index");
  return U(n);
}

static string atom(element x){
  if(x.is_string())return "s"+string(x.get_string().value());
  return "n"+to_string(x.get_uint64().value());
}

struct Audit {
  simdjson::dom::parser json;
  // Each required name has all its prefixes in this table. The empty
  // name always matches. Reject even a duplicate id for a needed prefix.
  map<U,map<string,U>> children;
  set<U> required;
  U nm=0,lev=0,decl=0;
  bool law=false,ty=false,lawName=false;

  void readNames(ifstream &file){
    string s;U last=0;
    while(getline(file,s)){
      auto row=json.parse(s).get_array().value();
      U n=id(row.at(0).value()),p=id(row.at(1).value());
      require(n>last && (!p||required.count(p)),"invalid name trie");
      require(children[p].emplace(atom(row.at(2).value()),n).second,"duplicate path");
      required.insert(n);last=n;
    }
    require(file.eof()&&last==20531457&&required.size()==2965,"incomplete name trie");
  }

  void member(element d){
    U n=id(d["name"]);
    require(n>0 && n<=nm,"declaration outside name range");
    ++decl;
    if(n==LAW){
      require(!law && id(d["type"])==1319600739 && id(d["value"])==1526699983 &&
        d["levelParams"].get_array().value().size()==0,"unexpected law");
      law=true;
    }
  }

  void metadata(const string &s){
    element row=json.parse(s).value();
    if(row["in"].error()==simdjson::SUCCESS){
      require(id(row["in"])==++nm,"name sequence");
      bool str=row["str"].error()==simdjson::SUCCESS;
      element data=row[str?"str":"num"].value();
      U p=id(data["pre"]);
      require(p<nm,"forward name reference");
      auto kids=children.find(p);
      if(kids!=children.end()){
        auto key=atom(data[str?"str":"i"].value());
        auto it=kids->second.find(key);
        if(it!=kids->second.end()){
          require(it->second==nm && required.erase(nm)==1,"structural name collision");
        }
      }
      if(nm==LAW){
        require(p==16074349 && str && data["str"].get_string().value()=="localToGlobal","law name");
        lawName=true;
      }
    } else if(row["il"].error()==simdjson::SUCCESS){
      require(id(row["il"])==++lev,"level sequence");
    } else {
      auto obj=row.get_object().value();
      require(obj.size()==1,"unexpected metadata");
      auto [kind,d]=*obj.begin();
      if(kind=="meta")return;
      if(kind=="inductive"){
        for(auto group:d.get_object().value())
          for(auto v:group.value.get_array().value())member(v);
      } else {
        if(id(d["name"])==LAW)require(kind=="thm","law is not a theorem");
        member(d);
      }
    }
  }

  void expr(const string &s,U index){
    auto i=s.rfind("\"ie\":");
    require(i!=string::npos,"expression id absent");
    U n;
    auto result=from_chars(s.data()+i+5,s.data()+s.size(),n);
    require(result.ec==errc()&&n==index,"expression id sequence");
    if(n==1319600739){
      require(s==R"({"const":{"name":16078379,"us":[]},"ie":1319600739})","law domain");
      ty=true;
    }
  }
};

int main(int argc,char **argv){
  try{
    ios::sync_with_stdio(false);cin.tie(nullptr);
    require(argc==5,"usage: cut base-prefix needed.ndjson extension.ndjson application.ndjson < selected.ndjson");
    Archive file(argv[1]);ifstream trie(argv[2]),tail(argv[3]),app(argv[4]);
    require(trie&&tail&&app,"missing file");
    Audit audit;audit.readNames(trie);
    string s,next;
    Digest base,selected,extension;
    U rows=0,expr=0,hits=0,count=0;
    require(bool(getline(cin,next)),"empty selection");
    for(auto &b:file.blocks){
      file.load(b);const char *p=file.buf.data(),*end=p+file.buf.size();
      require(expr==b.start,"block order");
      for(U j=0;j<b.rows;j++){
        U tag=file.read(p,end,expr,s);
        ++rows;base.line(s);
        if(tag){
          if(tag==12||expr==1319600739)audit.expr(s,expr);
          ++expr;
        }else audit.metadata(s);
        if(next==s){
          selected.line(next);++hits;
          require(bool(getline(cin,next)),"selection lacks extension");
        }
      }
      require(p==end,"trailing block data");
      if((rows&((1U<<27)-1))==0)cerr<<"Verified "<<rows<<" base rows\n";
    }
    require(base.hex()=="c3072ccce91fe4e6e9cd4019a5508ec39d721cca6058f24f0f20f2fb586dc5c7","MIT digest");
    require(expr==1691763039&&audit.nm==MAX_N&&audit.lev==23558,"index boundary");
    require(audit.law&&audit.lawName&&audit.ty,"law missing");
    require(!audit.required.empty()&&*audit.required.begin()>MAX_N,"missing prefix");
    cerr<<"MIT SHA-256 "<<base.hex()<<"\n";
    cerr<<"Base declarations "<<audit.decl<<" including constructors and recursors\n";
    cerr<<"Subsequence matched "<<hits<<" base rows in order\n";
    cerr<<"Confirmed localToGlobal : LocalToGlobal, universe arguments []\n";
    do{
      require(!cin.eof() && bool(getline(tail,s)) && next==s,"supplement mismatch");
      selected.line(next);extension.line(s);base.line(s);++count;
    }while(getline(cin,next));
    require(cin.eof()&&!getline(tail,s)&&tail.eof()&&count==1139461,"extension length");
    require(selected.hex()=="fe31390f079180f6690a353a98b821dda706e71235f4ac15a4d4b51135a485e1","selection digest");
    cerr<<"Selected SHA-256 "<<selected.hex()<<"\n";
    while(getline(app,s)){extension.line(s);base.line(s);}
    require(app.eof()&&extension.hex()=="670e8447450e978435e14ff6453cf20fd69145d538f38216c453ab133068cf1e","application digest");
    cerr<<"Extension and application SHA-256 "<<extension.hex()<<"\n";
    cerr<<"Composed export SHA-256 "<<base.hex()<<"\n";
    cerr<<"Verified inclusion, fresh indices, name separation and law type\n";
    return 0;
  }catch(const exception &e){cerr<<"Rejected: "<<e.what()<<"\n";return 1;}
}
