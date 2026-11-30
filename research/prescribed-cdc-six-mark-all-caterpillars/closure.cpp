#include "cuts.hpp"
int main(int argc,char**argv){
 size_t maxS=argc>=2?stoull(argv[1]):500000;
 c_init();
 unordered_set<RootState,RH> seen;
 F A{};on(A,1);
 Cut c;for(int m=0;m<64;m++)c[m]=m&1;
 RootState x=norm({mono(A,1),cap(c,1)});
 seen.insert(x);
 vector<RootState> curr{x};int k=0;
 map<pair<int,int>,long> hist;
 for(;!curr.empty();k++){
  vector<RootState>nxt;
  for(auto& f:curr){
   int s=useful(f.c),t=0;for(int j=0;j<6;j++)t+=f.c[1<<j]>0;
   hist[{s,t}]++;
   for(int j=0;j<6;j++){
    auto z=mono(f.f,j);int n=size(z);
    if(n>512||pure(z,n))continue;
    RootState w=norm({z,cap(f.c,j)});
    if(seen.insert(w).second)nxt.push_back(w);
    if(seen.size()>=maxS){cout<<"UNKNOWN at "<<k<<" "<<seen.size()<<endl;return 3;}
   }
  }
  cout<<k<<" layer "<<curr.size()<<" cum "<<seen.size()<<" next "<<nxt.size()<<endl;
  curr.swap(nxt);
 }
 for(auto &[k,n]:hist)cout<<"score "<<k.first<<" support "<<k.second<<" states "<<n<<endl;
 if(argc>=3){
  vector<RootState> v(seen.begin(),seen.end());sort(v.begin(),v.end());
  ofstream out(argv[2],ios::binary);
  for(auto& f:v)out.write((char*)&f,sizeof f);
 }
}
