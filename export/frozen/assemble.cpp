// Verify the embedding of the proof at the frozen type in the direct export.
// Run after the direct composition audit. This is a byte and name audit.
#define main direct_audit_main
#include "cut.cpp"
#undef main
int main(int argc, char **argv) {
  try {
    ios::sync_with_stdio(false); cin.tie(nullptr);
    require(argc==6,"usage: assemble BASE DIRECT RESTORE PATHS IDS < recovered.ndjson > readback.ndjson");
    Archive base(argv[1]),direct(argv[2]),restore(argv[3]);
    ifstream paths(argv[4]); Audit a; string line,next;
    while(getline(paths,line)){
      auto row=a.json.parse(line).get_array().value();
      U n=id(row.at(0).value()),p=id(row.at(1).value());
      require(n>p && (!p||a.required.count(p)),"missing prefix");
      require(a.required.insert(n).second,"duplicate name");
      require(a.children[p].emplace(atom(row.at(2).value()),n).second,"duplicate path");
    }
    require(paths.eof()&&a.required.size()==158,"incomplete paths");
    for(U n=20531458;n<=20531607;n++)require(a.required.count(n),"missing new name");
    ifstream ids(argv[5]);set<U> prefixIds;U idValue;
    while(ids>>idValue)require(prefixIds.insert(idValue).second,"duplicate readback name");
    require(ids.eof()&&prefixIds.size()==6502,"missing readback list");
    Digest all,part,selected; U matches=0,nrows=0;
    require(bool(getline(cin,next)),"empty selection");
    auto include=[&](){
      require(line==next,"selection mismatch");
      selected.line(next);++matches;
      if(!getline(cin,next)){require(cin.eof(),"broken selection");next.clear();}
    };
    for(Archive *file:{&base,&direct,&restore}){
      U start=a.decl; U index=file==&base?0:file==&direct?1691763039:1692882647;
      for(auto &b:file->blocks){
        require(index==b.start,"wrong archive position");
        file->load(b);const char *p=file->buf.data(),*end=p+file->buf.size();
        for(U j=0;j<b.rows;j++){
          U tag=file->read(p,end,index,line);
          all.line(line);
          if(file!=&base)cout<<line<<'\n';
          if(file==&restore)part.line(line);
          if(tag){
            if(file==&restore) a.expr(line,index);
            ++index;
          }else{
            // Two name ids from the first supplement are absent in D.
            if(file==&direct && a.nm==20531450 && line.find("\"in\":20531453,")!=string::npos)
              a.nm=20531452;
            U old=a.nm;
            a.metadata(line);
            if(file==&base && ((!old && line.find("\"meta\":")!=string::npos) ||
              (a.nm!=old && prefixIds.erase(a.nm))))cout<<line<<'\n';
          }
          if(file==&restore){
            if(++nrows<=2517) include();
          }else if(line==next) include();
        }
        require(p==end,"bad archive row count");
      }
      if(file==&base){
        require(all.hex()=="c3072ccce91fe4e6e9cd4019a5508ec39d721cca6058f24f0f20f2fb586dc5c7","MIT solution digest");
        cerr<<"MIT solution SHA-256 "<<all.hex()<<"\n";
      }else if(file==&direct){
        require(all.hex()=="b2e04a35818dd13868211e0b40a9317b75e5130d6ccb1fcaff1ee7ec43de019b","direct digest");
        require(a.nm==20531457 && a.lev==23859 && a.required.size()==150 &&
          *a.required.begin()==20531458,"incorrect direct boundary");
        cerr<<"Direct version SHA-256 "<<all.hex()<<"\n";
        cerr<<"Verified "<<matches<<" shared rows in the original order\n";
      }else{
        require(a.nm==20531607 && a.lev==23862 && index==1692884984 &&
          a.decl-start==40 && a.required.empty() && nrows==2522,"final boundary");
      }
    }
    cout.flush();require(cout.good()&&prefixIds.empty(),"incomplete readback");
    require(matches==11024399 && next.empty() && cin.eof(),"not all selected rows matched");
    require(selected.hex()=="50a508ef93a4ffbb7b63db05cc97a72fd03b733e9b8b979421dc7803ccce9a6a","selection digest");
    require(part.hex()=="5fdd8a1c1d72cef8bfa087c88c811a4d974486e7d8a806961f1bb7ff9fa84b58","restoration digest");
    cerr<<"Verified 2517 appended rows, 150 fresh names and 40 declarations including the final application\n";
    cerr<<"Recovered selection SHA-256 "<<selected.hex()<<"\n";
    cerr<<"Restoration SHA-256 "<<part.hex()<<"\n";
    cerr<<"Frozen export SHA-256 "<<all.hex()<<"\n";
    return 0;
  }catch(const exception &e){cerr<<"Rejected: "<<e.what()<<"\n";return 1;}
}
