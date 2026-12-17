#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using H=uint32_t;
vector<array<int,6>> perms;
array<array<array<H,32>,2>,720> tab;
int apply(int x,int odd,const array<int,6>&p){
 x|=(odd^(__builtin_popcount(unsigned(x))%2))<<5;int y=0;
 for(int j=0;j<6;j++)y|=(x>>j&1)<<p[j];return y&31;
}
H xorperm(H a,int s){
 if(s&1)a=((a&0x55555555)<<1)|((a&0xAAAAAAAA)>>1);
 if(s&2)a=((a&0x33333333)<<2)|((a&0xCCCCCCCC)>>2);
 if(s&4)a=((a&0x0F0F0F0F)<<4)|((a&0xF0F0F0F0)>>4);
 if(s&8)a=((a&0x00FF00FF)<<8)|((a&0xFF00FF00)>>8);
 if(s&16)a=(a<<16)|(a>>16);return a;
}
H sum(H a,H b){H z=0;for(H x=a;x;x&=x-1)z|=xorperm(b,__builtin_ctz(x));return z;}
U mk(H p,H v){return (U(p)<<32)|v;} H high(U x){return x>>32;} H low(U x){return static_cast<H>(x);}
struct Orb{U base;vector<pair<U,int>> variants;int support;};
vector<Orb> orbits;
unordered_set<U> have;
int support(U z){int s=0;for(int t=0;t<2;t++){
 H X=t?low(z):high(z);for(H x=X;x;x&=x-1){int j=__builtin_ctz(x);s|=j|((t^(__builtin_popcount(j)&1))<<5);}
 }return s;}
void add(U x){
 if(have.count(x))return;
 set<U> v;
 for(int i=0;i<720;i++){
  H h=0,l=0;
  for(H q=high(x);q;q&=q-1)h|=tab[i][0][__builtin_ctz(q)];
  for(H q=low(x);q;q&=q-1)l|=tab[i][1][__builtin_ctz(q)];
  v.insert(mk(h,l));
 }
 vector<pair<U,int>> variants;
 for(U z:v){have.insert(z);variants.emplace_back(z,support(z));}
 orbits.push_back({*v.begin(),std::move(variants),support(*v.begin())});
}
int main(){
 array<int,6> p{0,1,2,3,4,5};do perms.push_back(p);while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<720;i++)for(int t=0;t<2;t++)for(int j=0;j<32;j++)tab[i][t][j]=H(1)<<apply(j,t,perms[i]);
 add(mk(1,2));uint64_t trials=0,accepted=0;
 for(int i=0;i<orbits.size();i++){
  U a=orbits[i].base;int A=orbits[i].support;
  if(i%100==0)cerr<<"orbits processed/frontier "<<i<<"/"<<orbits.size()<<" literal "<<have.size()<<" probes "<<trials<<"\n";
  for(int j=0;j<=i;j++){
   auto variants=orbits[j].variants;
   for(auto [b,B]:variants){
    ++trials;
    H v=sum(high(a),low(b))|sum(low(a),high(b));
    if(__builtin_popcount(v)>10)continue;
    int s=A|B;
    if(s==63){cerr<<"FULL low<=10 "<<hex<<a<<" "<<b<<" V="<<v<<"\n";return 2;}
    H p=sum(low(a),low(b));
    if(__builtin_popcount(p)>10)continue;
    auto z=mk(p,v);if(support(z)!=s)return 3;
    add(z);++accepted;
   }
  }
 }
 array<int,7>N{},M{};
 for(auto& r:orbits){N[__builtin_popcount(r.support)]++;M[__builtin_popcount(r.support)]+=r.variants.size();}
 cout<<"exact width<=10 projection closure trials "<<trials<<" accepted "<<accepted<<" orbit/labelled counts ";
 for(int i=1;i<=6;i++)cout<<N[i]<<"/"<<M[i]<<" ";
 cout<<" full-support low<=10 roots none\n";
 ofstream fout("labelled.txt");
 for(auto const& o:orbits)for(auto [x,s]:o.variants)fout<<hex<<o.base<<" "<<x<<"\n";
 return 0;
}
