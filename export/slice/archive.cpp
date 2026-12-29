// Seekable lossless archive for Lean NDJSON. Require SHA-256 after decoding.
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>
#include <algorithm>
#include <zstd.h>
using namespace std;
using U=uint32_t;
using L=uint64_t;
static void require(bool ok,const char *msg) { if(!ok) throw runtime_error(msg); }
static size_t checked(size_t n) { if(ZSTD_isError(n)) throw runtime_error(ZSTD_getErrorName(n)); return n; }
struct Block { L offset; U raw,packed,start,rows; };
static const string_view infos[]={"default","implicit","strictImplicit","instImplicit"};
static void put(string &out,U i) {
  while(i>=128){out+=char((i&127)|128);i>>=7;}
  out+=char(i);
}
static U get(const char *&p,const char *end) {
  U x=0;
  for(int i=0;i<=28;i+=7) {
    require(p<end,"short varint");
    auto y=(unsigned char)*p++;
    x|=U(y&127)<<i;
    if(y<128) return x;
  }
  throw runtime_error("long varint");
}
static void number(string &s,U x) {
  char tmp[16];s.append(tmp,to_chars(tmp,tmp+sizeof tmp,x).ptr);
}
static constexpr string_view prefix=R"({"app":{"arg":)", fp=R"({"forallE":{"binderInfo":")", ip=R"({"ie":)", lp=R"(,"lam":{"binderInfo":")";
static void appLine(string &s,U i,U a,U f) {
  s=prefix;number(s,a);s+=R"(,"fn":)";number(s,f);s+=R"(},"ie":)";number(s,i);s+='}';
}
static void bindLine(string &s,U i,U tag,U body,U name,U type) {
  if(tag<4)s=fp;
  else {s=ip;number(s,i);s+=lp;}
  s+=infos[tag%4];s+=R"(","body":)";number(s,body);s+=R"(,"name":)";number(s,name);
  s+=R"(,"type":)";number(s,type);
  if(tag<4) {s+=R"(},"ie":)";number(s,i);s+='}';} else s+="}}";
}
static bool parseN(const char *&p,const char *end,U &x) {
  if(p>=end)return false;
  auto r=from_chars(p,end,x);p=r.ptr;return r.ec==errc();
}
static void encodeLine(string &raw,const string &line,U &i,string &tmp) {
  auto b=line.data(),p=b,end=b+line.size();
  U a,f,n,t,idx;
  if(line.compare(0,prefix.size(),prefix)==0) {
    p+=prefix.size();
    if(parseN(p,end,a) && end-p>6 && (p+=6,parseN(p,end,f))) {
      appLine(tmp,i,a,f);
      if(tmp==line) {
        U da=i-a,df=i-f;
        if(da<=7&&df<=25) raw+=char(16+da*26+df);
        else if(da==1) {raw+=char(2);put(raw,df);}
        else if(df==1) {raw+=char(3);put(raw,da);}
        else {raw+=char(1);put(raw,da);put(raw,df);}
        ++i;return;
      }
    }
  } else {
    int tag=-1;
    if(line.compare(0,fp.size(),fp)==0) {p=b+fp.size();tag=0;}
    else if(line.compare(0,ip.size(),ip)==0) {
      p=b+ip.size();
      if(parseN(p,end,idx)&&idx==i&&line.compare(p-b,lp.size(),lp)==0){p+=lp.size();tag=4;}
    }
    if(tag!=-1)for(U k=0;k<4;k++){
      if(line.compare(p-b,infos[k].size(),infos[k])!=0)continue;
      p+=infos[k].size();
      if(end-p>9&&(p+=9,parseN(p,end,a))&&end-p>8&&(p+=8,parseN(p,end,n))&&
         end-p>8&&(p+=8,parseN(p,end,t))) {
        bindLine(tmp,i,tag+k,a,n,t);
        if(tmp==line) {
          raw+=char(4+tag+k);put(raw,i-a);put(raw,n);put(raw,i-t);
          ++i;return;
        }
      }
      break;
    }
  }
  bool expr=line.find("\"ie\":")!=string::npos;
  raw+=char(expr?12:0);put(raw,line.size());raw+=line;
  if(expr)++i;
}
static void writeFile(FILE *f,const void *p,size_t n) {require(f&&fwrite(p,1,n,f)==n,"cannot write archive");}
static void encode(const string &base,U first) {
  FILE *f=fopen((base+".bin").c_str(),"wbx"),*index=fopen((base+".idx").c_str(),"wbx");
  require(f&&index,"archive exists or cannot be created");
  U next=first;L count=0,bytes=0,off=0,report=0;
  string tmp,line,raw;vector<char>z;
  while(cin.peek()!=EOF) {
    U start=next,rows=0;raw.clear();
    while(rows<262144&&getline(cin,line)) {encodeLine(raw,line,next,tmp);count++;bytes+=line.size()+1;rows++;}
    require(raw.size()<1ull<<31&&rows,"oversize or empty block");
    z.resize(ZSTD_compressBound(raw.size()));
    U len=checked(ZSTD_compress(z.data(),z.size(),raw.data(),raw.size(),3));
    Block h{off,(U)raw.size(),len,start,rows};
    writeFile(f,z.data(),len);writeFile(index,&h,sizeof h);off+=len;
    if(count>report){report+=25000000;cerr<<count<<" rows, "<<next<<" expressions, "<<bytes<<" raw, "<<off<<" packed\n";}
  }
  require(!cin.bad()&&fclose(f)==0&&fclose(index)==0,"failed to complete archive");
  cerr<<"End "<<count<<" rows, "<<next<<" expressions, "<<bytes<<" raw, "<<off<<" packed\n";
}
struct Archive {
  FILE *f;
  vector<Block> blocks;
  vector<char> compressed;
  string buf;
  explicit Archive(const string &base) {
    f=fopen((base+".bin").c_str(),"rb");
    FILE *ix=fopen((base+".idx").c_str(),"rb");require(f&&ix,"archive missing");
    Block b;
    while(fread(&b,sizeof b,1,ix)==1) blocks.push_back(b);
    require(feof(ix)&&!blocks.empty(),"index error");fclose(ix);
  }
  ~Archive() {fclose(f);}
  void load(const Block &b) {
    compressed.resize(b.packed);buf.resize(b.raw);
    require(!fseeko(f,b.offset,SEEK_SET)&&fread(compressed.data(),1,b.packed,f)==b.packed,"short read");
    require(checked(ZSTD_decompress(buf.data(),buf.size(),compressed.data(),b.packed))==b.raw,"size mismatch");
  }
  static unsigned read(const char *&p,const char *end,U i,string &s) {
    require(p<end,"missing tag");
    U tag=(unsigned char)*p++;
    if(tag==0||tag==12) {
      U len=get(p,end);require(end-p>=len,"short row");s.assign(p,len);p+=len;return tag;
    }
    if(tag>=4&&tag<12) {
      U body=i-get(p,end), name=get(p,end), type=i-get(p,end);
      bindLine(s,i,tag-4,body,name,type);
    } else {
      U a,f;
      if(tag>=16&&tag<224) {a=(tag-16)/26;f=(tag-16)%26;}
      else {require(tag<4,"wrong tag");a=tag==2?1:get(p,end);f=tag==3?1:get(p,end);}
      appLine(s,i,i-a,i-f);
    }
    return tag;
  }
  void decode() {
    U next=blocks.front().start;
    string s;
    for(auto &b:blocks) {
      load(b);const char *p=buf.data(),*end=p+buf.size();
      require(next==b.start,"index mismatch");
      for(U j=0;j<b.rows;j++) {
        next+=read(p,end,next,s)!=0;
        cout<<s<<'\n';
      }
      require(p==end&&cout.good(),"wrong record count");
    }
  }
};
#ifndef SLICE
int main(int argc,char **argv) {
  try {
    ios::sync_with_stdio(false);cin.tie(nullptr);
    require((argc==3||argc==4),"usage: archive pack|unpack prefix");
    if(string(argv[1])=="pack") encode(argv[2],argc==4?stoul(argv[3]):0);
    else if(string(argv[1])=="unpack") Archive(argv[2]).decode();
    else throw runtime_error("unknown operation");
    return 0;
  }catch(const exception &e){cerr<<e.what()<<'\n';return 1;}
}
#endif
