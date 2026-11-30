#include "cuts.hpp"
#include <immintrin.h>
struct Info{int n,support;RootState x;};
using Key=array<uint8_t,12>;
Key key(Cut const&c){
 Key r;for(int i=0;i<6;i++){r[i]=c[1<<i];r[6+i]=c[63^(1<<i)];}return r;
}
int support(Key const&f){return count_if(f.begin(),f.begin()+6,[](auto v){return v!=0;});}
int score(Key const&f){return accumulate(f.begin(),f.begin()+6,0);}
using U=uint64_t;
struct Slot {int n;RootState x;};
struct Band {
 vector<Slot> V;
 F core; vector<uint16_t> probes;
 vector<U> data, column;
 int chunks; vector<array<uint8_t,64>> cutBlocks;
 void build(){
  sort(V.begin(),V.end(),[](auto&a,auto&b){return pair{a.n,a.x}<pair{b.n,b.x};});
  chunks=(V.size()+63)/64;
  data.resize(chunks*1024);
  array<int,1024>N{};
  core=V[0].x.f;
  for(int i=0;i<(int)V.size();i++){
   auto f=V[i].x.f;for(int b=0;b<16;b++)core[b]&=f[b];
   each(f,[&](int x){data[(i/64)*1024+x]|=U(1)<<(i%64);++N[x];});
  }
  vector<int> order(1024);iota(order.begin(),order.end(),0);
  sort(order.begin(),order.end(),[&](int a,int b){return pair{N[a],a}>pair{N[b],b};});
  for(int i:order)if(N[i])probes.push_back(i);
 }
};
map<Key,Band> Ls,Rs;
bool match(F const& f,F const&g,Map const&mp){
 for(int b=0;b<16;b++)for(U z=g[b];z;z&=z-1){int x=mp[64*b+countr_zero(z)];if(f[x>>6]>>(x&63)&1)return true;}return false;
}
bool testcut(Cut const&a,Cut const& b,array<uint8_t,64>const& q){
 for(int m=1;m<63;m++)if(a[q[m]]+b[m]<4)return false;
 return true;
}
void insertM(map<Key,Band>&M,RootState s){M[key(s.c)].V.push_back({size(s.f),s});}
int main(int argc,char**argv){
 assert(argc>=4);
 bool center=stoi(argv[3]); int lim=argc>4?stoi(argv[4]):9999999; c_init();
 ifstream in(argv[1],ios::binary), left(argv[2],ios::binary);RootState z;
 unordered_set<RootState,RH> distinct;
 while(in.read((char*)&z,sizeof z))insertM(Rs,z);
 while(left.read((char*)&z,sizeof z)){
  if(!center){insertM(Ls,z);continue;}
  for(int j=0;j<6;j++){
   auto f=mono(z.f,j);int w=size(f);
   if(w<=512||w>=1023||pure(f,w))continue;
   auto a=norm({f,cap(z.c,j)});
   if(distinct.insert(a).second) insertM(Ls,a);
  }
 }
 for(auto&[k,b]:Rs)b.build();
 for(auto&[k,b]:Ls)b.build();
 cout<<"init "<<Rs.size()<<" right keys / "<<Ls.size()<<" central keys "<<distinct.size()<<endl;
 uint64_t ngrp=0,np=0,nfast=0,nrow=0,ndisj=0,nweak=0, nret=0;
 auto const&A=Ls;
 for(auto const&[a,L]:A){
  if(++ngrp>lim)break;
  auto ls=support(a),lsc=score(a);
  for(auto const&[b,G]:Rs){

   if(lsc+score(b)<24)continue;
   if(L.V[0].n+G.V[0].n>1024)continue;
   constexpr int NN=6;
   unsigned elig[NN]={};
   for(int j=0;j<NN;j++)for(int i=0;i<NN;i++)if(a[i]+b[j]>=4&&a[6+i]+b[6+j]>=4)elig[j]|=1u<<i;
   if(find(elig,elig+NN,0u)!=elig+NN)continue;
   for(int p=0;p<720;p++){
    auto &q=perms[p];
    if(!(elig[0]>>q[0]&elig[1]>>q[1]&elig[2]>>q[2]&elig[3]>>q[3]&elig[4]>>q[4]&elig[5]>>q[5]&1))continue;
    ++np;
    Map const& A=actions[p];
    if(match(L.core,G.core,A)){++nfast;continue;}
    array<pair<uint16_t,uint64_t>,1024> ps,co;
    int ns=0,nc=0;
    each(G.core,[&](int x){int y=A[x];co[nc++]={y>>6,U(1)<<(y&63)};});
    for(int x:G.probes){int y=A[x];ps[ns++]={y>>6,U(1)<<(y&63)};}
    for(auto const& l:L.V){
     if(l.n+G.V[0].n>1024)break;
     ++nrow;
     bool cheap=false;
     for(int i=0;i<nc;i++) if(l.x.f[co[i].first]&co[i].second){cheap=true;break;}
     if(cheap)continue;
     int h=upper_bound(G.V.begin(),G.V.end(),1024-l.n,[](int w,Slot const&c){return w<c.n;})-G.V.begin();
     for(int chunk=0;64*chunk<h;chunk++){
      U v=(h-64*chunk>=64)?~U(0):(U(1)<<(h-64*chunk))-1;
      auto d=G.data.data()+1024*chunk;
      for(int i=0;i<ns&&v;i++)if(l.x.f[ps[i].first]&ps[i].second) v&=~d[G.probes[i]];
      while(v){
       int k=64*chunk+countr_zero(v);v&=v-1;++ndisj;
       auto const& g=G.V[k]; /* Only singleton costs are retained; a disjoint is inconclusive. */
       ++nret;cout<<"INCONCLUSIVE DISJOINT "<<ngrp<<" widths "<<l.n<<','<<g.n<<" perm "<<p<<endl;
       for(auto x:l.x.f)cout<<hex<<x<<' ';cout<<dec<<'\n';
       for(auto x:g.x.f)cout<<hex<<x<<' ';cout<<dec<<'\n';
       return 42;
      }
     }
    }
   }
  }
  if(ngrp%20==0)
   cout<<"groups "<<ngrp<<" matching perms "<<np<<" core "<<nfast<<" rows "<<nrow<<" disjoint "<<ndisj<<" weak "<<nweak<<endl;
 }
 cout<<"count "<<ngrp<<" matching perms "<<np<<" core "<<nfast<<" rows "<<nrow<<" disjoint "<<ndisj<<" weak "<<nweak<<" survive "<<nret<<endl;
}
