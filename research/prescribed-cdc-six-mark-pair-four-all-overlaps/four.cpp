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
 if(argc!=4)return 3;
 vector<pair<uint64_t,string>> four;
 ifstream data(argv[3]);uint64_t f;string c;
 while(data>>hex>>f>>c)four.emplace_back(f,c);
 cout<<"four labelled "<<four.size()<<endl;
 auto exact4=[&](uint64_t f,string const&c,array<int,4> const&id){
   RootState r{};
   for(int z=0;z<64;z++)if(f>>z&1){
    int load[4]{z&3,z>>2&3,z>>4&3,1^(z&3)^(z>>2&3)^(z>>4&3)};
    int h=0,l=0;for(int j=0;j<4;j++){h|=(load[j]>>1)<<id[j];l|=(load[j]&1)<<id[j];}
    on(r.f,32*(h&31)+(l&31));
   }
   for(int z=0;z<64;z++){
    int q=0;for(int j=0;j<4;j++)q|=(z>>id[j]&1)<<j;
    r.c[z]=c[q]-48;
   }
   return r;
 };
 auto x=pairStates(0,1);
 vector<RootState> curr;
 unsigned total=0;
 for(auto id:{array<int,4>{2,3,4,5},array<int,4>{0,2,3,4},array<int,4>{0,1,2,3}}){
  unsigned t=0;int low=1024,high=0;
  for(auto const&a:x)for(auto const&[f,c]:four){
   auto v=fork(a,exact4(f,c,id));int n=size(v.f);
   if(pure(v.f,n))continue;
   ++t;low=min(low,n);high=max(high,n);
   v.c=projection(v.c);v=norm(v);
   if(seen.insert(v).second)curr.push_back(v);
  }
  total+=t;
  cout<<"layout "<<id[0]<<id[1]<<id[2]<<id[3]<<" actual period-free "<<t<<" width "<<low<<".."<<high<<endl;
 }
 cout<<"live total seeds "<<total<<" canonical seeds "<<curr.size()<<endl;
 if(maxS==0)return 0;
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
