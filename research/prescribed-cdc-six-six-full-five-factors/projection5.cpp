#include <bits/stdc++.h>
using namespace std;using U=uint32_t;using H=uint16_t;
H shift[65536][16];
vector<array<int,5>> perms;
vector<pair<H,H>> ptable[120];
int apply(int x,int odd,const array<int,5>&p){
 x|=(odd^(__builtin_popcount(unsigned(x))%2))<<4;int y=0;
 for(int j=0;j<5;j++)y|=(x>>j&1)<<p[j];return y&15;
}
H sum(H a,H b){H z=0;for(U x=a;x;x&=x-1)z|=shift[b][__builtin_ctz(x)];return z;}
U mk(H p,H v){return (U(p)<<16)|v;} H high(U x){return x>>16;} H low(U x){return x&65535;}
struct Orb{U base;set<U> variants;int support;};
vector<Orb> orbits;
unordered_set<U> have;
int support(U z){int s=0;for(int t=0;t<2;t++){
 H X=t?low(z):high(z);for(U x=X;x;x&=x-1){int j=__builtin_ctz(x);s|=j|((t^(__builtin_popcount(j)&1))<<4);}
 }return s;}
void add(U x){
 if(have.count(x))return;
 set<U> v;
 for(int i=0;i<120;i++)v.insert(mk(ptable[i][high(x)].first,ptable[i][low(x)].second));
 orbits.push_back({*v.begin(),v,support(*v.begin())});
 for(U z:v)have.insert(z);
}
int main(){
 for(int a=1;a<65536;a++)for(int j=0;j<16;j++)
 shift[a][j]=shift[a&(a-1)][j]|(1<<(__builtin_ctz(a)^j));
 array<int,5> p{0,1,2,3,4};do perms.push_back(p);while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<120;i++){
  auto& pv=ptable[i];pv.resize(65536);
  for(int a=1;a<65536;a++){
   int j=__builtin_ctz(a),b=a&(a-1);
   pv[a]={H(pv[b].first|(1<<apply(j,0,perms[i]))),H(pv[b].second|(1<<apply(j,1,perms[i])))};
  }
 }
 add(mk(1,2));uint64_t trials=0;int m=16;
 for(int i=0;i<orbits.size();i++){
  U a=orbits[i].base;
  for(int j=0;j<=i;j++){
   auto variants=orbits[j].variants;
   for(U b:variants){
    ++trials;
    H v=sum(high(a),low(b))|sum(low(a),high(b));
    if(__builtin_popcount(v)>6)continue;
    int s=support(a)|support(b);
    if(s==31){cerr<<"FULL low<=6 "<<hex<<a<<" "<<b<<" V="<<v<<"\n";return 2;}
    H p=sum(low(a),low(b));
    if(__builtin_popcount(p)>6)continue;
    auto z=mk(p,v);if(support(z)!=s)return 3;
    add(z);
   }
  }
 }
 array<int,6>N{},M{};
 for(auto& r:orbits){N[__builtin_popcount(r.support)]++;M[__builtin_popcount(r.support)]+=r.variants.size();}
 cout<<"exact width<=6 projection closure trials "<<trials<<" orbit/labelled counts ";
 for(int i=1;i<=5;i++)cout<<N[i]<<"/"<<M[i]<<" ";
 cout<<" full-support low<=6 roots none\n";
}
