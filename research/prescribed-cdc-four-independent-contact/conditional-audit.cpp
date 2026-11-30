#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;using F=array<U,2>;
struct Hash{size_t operator()(F const&f)const{return f[0]*0xb795e160c960f1afULL^rotl(f[1],31);}};
uint16_t xor16[16][65536];
int mask;
U tw(U u,int a){
 U out=0;for(int k=0;k<4;k++)out|=U(xor16[a&15][(u>>(16*k))&65535])<<(16*(k^(a>>4)));
 return out;
}
U asum(U u,U v){
 if(popcount(u)>popcount(v))swap(u,v);
 U ans=0;for(;u;u&=u-1)ans|=tw(v,countr_zero(u));
 return ans;
}
template<class G>void each(U z,G f){for(;z;z&=z-1)f(countr_zero(z));}
U parityTwist(U a){
 U b=0;each(a,[&](int i){b|=U(1)<<(i^(popcount(unsigned((i>>1)&mask))&1));});return b;
}
struct V{F a;U twist;int support;};
int supp(F const&a){
 int s=0;for(int j=0;j<2;j++)each(a[j],[&](int i){int w=i>>1;s|=w|((j^(popcount(unsigned(w))&1))<<5);});return s;
}
F remap(F const&a,array<int,6> const&p){
 F z{};
 for(int k=0;k<2;k++)each(a[k],[&](int x){
  int w=x>>1;w|=(k^(popcount(unsigned(w))&1))<<5;int q=0;
  for(int i=0;i<6;i++)q|=(w>>i&1)<<p[i];q&=31;
  z[k]|=U(1)<<(2*q+(x&1));
 });
 return z;
}
int main(int argc,char**argv){
 assert(argc==3);int r=stoi(argv[1]);mask=(1<<r)-1;
 for(int a=0;a<16;a++)for(unsigned v=1;v<65536;v++)
  xor16[a][v]=xor16[a][v&(v-1)] | (1U<<(countr_zero(v)^a));
 vector<array<int,6>> perm;array<int,6> q{};iota(q.begin(),q.end(),0);
 do{bool good=true;for(int i=0;i<6;i++)good&=(i<r)==(q[i]<r);if(good)perm.push_back(q);}while(next_permutation(q.begin(),q.end()));
 ifstream in(argv[2]);F row{};int s,k;
 struct R{V a;vector<V> O;};
 vector<R>T;vector<F> covered[64];unordered_set<F,Hash> orbitset;
 int Erep=100,Drep=100,nfull=0;
 while(in>>hex>>row[0]>>row[1]>>dec>>s>>k){
  assert(supp(row)==s);set<F> imgs;for(auto const&p:perm)imgs.insert(remap(row,p));
  assert(imgs.size()==k);R rec{{row,parityTwist(row[1]),s},{}};
  for(auto const&a:imgs){assert(orbitset.insert(a).second);int t=supp(a);rec.O.push_back({a,parityTwist(a[1]),t});covered[t].push_back(a);}
  T.push_back(move(rec));
  if(s==63){++nfull;Drep=min(Drep,popcount(row[0]));Erep=min(Erep,popcount(row[1]));}
 }
 for(int i=0;i<6;i++){
  F l{U(1)<<(i<r), U(1)<<(2*((1<<i)&31))};assert(orbitset.contains(l));
 }
 auto w=[](F a){return popcount(a[0])+popcount(a[1]);};
 for(auto &list:covered)sort(list.begin(),list.end(),[&](F a,F b){return w(a)<w(b);});
 unordered_set<F,Hash> done; done.reserve(500000);
 U all=0,full=0;int E=100,D=100;
 for(int i=0;i<T.size();i++){
  V const&a=T[i].a;
  for(int j=i;j<T.size();j++)for(auto&b:T[j].O){
   ++all;int supp=a.support|b.support;
   U X=asum(a.a[1],b.twist);F z{X|parityTwist(X),asum(a.a[0],b.twist)|asum(b.a[0],a.twist)};
   if(done.insert(z).second){
    bool ok=false;for(auto const&lo:covered[supp])if(!(lo[0]&~z[0])&&!(lo[1]&~z[1])){ok=true;break;}
    assert(ok);
   }
   if(a.support==63&&b.support==63){
    ++full;D=min(D,popcount(z[0]));E=min(E,popcount(z[1]));
   }
  }
 }
 cout<<"independent split "<<r<<" orbits "<<T.size()<<" labelled "<<orbitset.size()<<" joins "<<all<<" unique "<<done.size()
     <<" full "<<nfull<<" min D/E "<<Drep<<"/"<<Erep<<" full/full min "<<D<<"/"<<E<<" via "<<full<<endl;
}
