#define HTARGET_LIBRARY
#include "HTARGET555.cpp"
bool subsets(F a,F b){for(int i=0;i<4;i++)if(a.b[i]&~b.b[i])return false;return true;}
int main(int argc,char**argv){
 if(argc!=4)return 2;init();initC();inits();demands();initMore();
 ifstream g(argv[2]);W a,b;unsigned s,d;
 unordered_map<U,vector<uint16_t>> modes;
 size_t logged=0;
 while(g>>hex>>a>>b>>s>>d){modes[(U(a)<<32)|b].push_back(s);logged++;}
 cerr<<"anchor ghost rows "<<logged<<" distinct pairs "<<modes.size()<<endl;
 if(logged!=113366)return 3;
 ifstream in(argv[1]);F f;C c;
 unordered_map<W,vector<Exact>> thin;
 vector<vector<pair<F,C>>> vert(65536);
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int d;in>>d;c.a[j]=d;}
  if(support(f)!=31)continue;
  bool addThin=!rich(f),addVert=!hats(f)&&cabs(f);
  if(!addThin&&!addVert)continue;
  unordered_set<F,Hash> seen;
  for(int p=0;p<120;p++){
   auto h=tr(f,pl[p]);if(!seen.insert(h).second)continue;auto d=cp(c,p);
   if(addThin)thin[sigV(h)].push_back(realize(h,d));
   if(addVert)vert[cabs(h)].push_back({h,d});
  }
 }
 ofstream out(argv[3]);
 size_t pairs=0,xa=0,cv=0,full=0,rc=0,did=0;
 for(auto [u,z]:modes){
  auto &aa=thin.at(u>>32);auto &bb=thin.at(W(u));
  for(auto const&A:aa)for(auto const&B:bb){
   pairs++;
   if(!okShared[get(A.c,16)][get(B.c,16)])continue;
   ++xa;
   F m=noMatch(A,B);int v=cabs(m);
   if(!v)continue;
   for(int k:z){
    if(k&~v)continue;
    for(auto const&[f,c]:vert[k]){
     cv++;
     if(!subsets(f,m))continue;
     full++;
     if(!testCuts(A.c,B.c,c))continue;
     rc++;
     if(!relative(f,A,B))continue;
     did++;
     if(did<=1000){
      for(U x:A.f.b)out<<hex<<x<<" ";for(U x:B.f.b)out<<x<<" ";for(U x:f.b)out<<x<<" ";
      out<<endl;
     }
    }
   }
  }
 }
 cerr<<"DONE exact pairs "<<pairs<<" c-eligible "<<xa<<" tested V "<<cv<<" color disj "<<full<<" cut possible "<<rc<<" rel possible "<<did<<endl;
}
