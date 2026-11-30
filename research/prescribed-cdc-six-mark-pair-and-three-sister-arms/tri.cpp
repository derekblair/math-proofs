#include "cuts.hpp"
int main(int argc,char**argv){
 size_t maxS=argc>=2?stoull(argv[1]):500000;
 c_init();
 unordered_set<RootState,RH> seen;
 auto cherry=[&](int a,int b){
  F f{};on(f,(1<<a)&31);
  Cut c;for(int m=0;m<64;m++)c[m]=m>>a&1;
  return RootState{mono(f,b),cap(c,b)};
 };
 auto leaf=[&](int a){
  F f{};on(f,(1<<a)&31);
  Cut c;for(int m=0;m<64;m++)c[m]=m>>a&1;
  return RootState{f,c};
 };
 auto fork=[&](RootState const&a,RootState const&b){
  F f{};each(a.f,[&](int x){each(b.f,[&](int y){
      on(f,L[x]^R[y]);on(f,R[x]^L[y]);
  });});
  Cut c;for(int m=0;m<64;m++)c[m]=min({4,a.c[m]+b.c[m],1+a.c[63^m]+b.c[63^m]});
  return RootState{f,c};
 };
 auto pairStates=[&](int a,int b){
   set<RootState> w{leaf(a),leaf(b)};
   for(;;){
    auto v=w;
    for(auto const& x:w)for(auto const& y:w){
      auto h=fork(x,y);
      if(!pure(h.f,size(h.f)))v.insert(h);
    }
    if(v==w)break;
    w.swap(v);
   }
   assert(w.size()==5);
   w.erase(leaf(a));w.erase(leaf(b));return w;
 };
 auto tripleStates=[&](int a,int b,int c){
   set<RootState> w{leaf(a),leaf(b),leaf(c)};
   for(;;){
    auto v=w;
    for(auto const& x:w)for(auto const& y:w){
      auto h=fork(x,y);
      if(!pure(h.f,size(h.f)))v.insert(h);
    }
    if(v==w)break;
    w.swap(v);
   }
   assert(w.size()==118);
   set<RootState> V;
   for(auto const& z:w)if(z.c[1<<a]&&z.c[1<<b]&&z.c[1<<c])V.insert(z);
   assert(V.size()==106);
   return V;
 };
 auto x=pairStates(0,1);
 vector<RootState> curr;
 for(auto B:{tripleStates(2,3,4),tripleStates(0,2,3),tripleStates(0,1,2)})
  for(auto const&a:x)for(auto const&b:B){
   auto v=norm(fork(a,b));
   if(!pure(v.f,size(v.f))&&seen.insert(v).second)curr.push_back(v);
  }
 cout<<"exact local bases 3 full-two and 106 full-three; basal canonical seeds "<<curr.size()<<endl;
 int k=0;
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
