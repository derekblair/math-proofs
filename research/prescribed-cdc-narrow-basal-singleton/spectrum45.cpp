#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using Pair=pair<U,U>;
using Word=array<int,5>;
const array<int,4>L{0,2,1,3},R{0,3,1,2};
using Spec=vector<pair<Pair,int>>;
vector<Word> profile(array<U,4> f,int k){
 int r=k-1,s=(1<<r)-1;
 vector<Word>P;
 for(int w=0;w<4;w++)for(auto z=f[w];z;z&=z-1){
  int q=64*w+__builtin_ctzll(z),p=q>>r,v=q&s;
  p|=(__builtin_popcount(p)&1)<<r;v|=(1^(__builtin_popcount(v)&1))<<r;
  Word a{};for(int i=0;i<k;i++)a[i]=2*(p>>i&1)+(v>>i&1);
  P.push_back(a);
 }
 return P;
}
pair<int,int> traits(vector<Word> const&v,int k){
 int support=0,dirty=0;
 for(auto& w:v)for(int i=0;i<k;i++)if(w[i])support|=1<<i;else dirty|=1<<i;
 return {support,dirty};
}
Spec shape(vector<Word> const&v, vector<int> const& ex, vector<int> const& sh){
 array<U,16> a{},b{};
 for(auto&x:v){
  int i=0,j=0,s=0,t=0;
  for(int p:ex){i=4*i+L[x[p]];j=4*j+R[x[p]];}
  for(int p:sh){s=4*s+L[x[p]];t=4*t+R[x[p]];}
  a[i]|=1ULL<<s;b[j]|=1ULL<<t;
 }
 map<Pair,int> m;int ln=0,rn=0;
 for(int u=0;u<16;u++){
  if(a[u]||b[u])++m[{a[u],b[u]}];
  ln+=__builtin_popcountll(a[u]);rn+=__builtin_popcountll(b[u]);
 }
 assert(ln==v.size()&&rn==v.size());
 return {m.begin(),m.end()};
}
U shift(U a,int s){
 if(s&1)a=((a&0x5555555555555555ULL)<<1)|((a&0xAAAAAAAAAAAAAAAAULL)>>1);
 if(s&2)a=((a&0x3333333333333333ULL)<<2)|((a&0xCCCCCCCCCCCCCCCCULL)>>2);
 if(s&4)a=((a&0x0F0F0F0F0F0F0F0FULL)<<4)|((a&0xF0F0F0F0F0F0F0F0ULL)>>4);
 if(s&8)a=((a&0x00FF00FF00FF00FFULL)<<8)|((a&0xFF00FF00FF00FF00ULL)>>8);
 if(s&16)a=((a&0x0000FFFF0000FFFFULL)<<16)|((a&0xFFFF0000FFFF0000ULL)>>16);
 if(s&32)a=(a<<32)|(a>>32);return a;
}
U conv(U a,U b){
 if(__builtin_popcountll(a)>__builtin_popcountll(b))swap(a,b);
 U c=0;for(;a;a&=a-1)c|=shift(b,__builtin_ctzll(a));return c;
}
struct Shape {vector<pair<int,int>> atom;int volume=0;};
int main(int argc,char**argv){
 if(argc!=3)return 1;
 set<Spec> X,Y;ifstream A(argv[1]),B(argv[2]);
 U x,y;int a=0,b=0;
 while(A>>hex>>x>>y){
  auto P=profile({x,0,0,0},4);auto [s,d]=traits(P,4);
  if(s==15&&(d&8)){X.insert(shape(P,{3},{0,1}));++a;}
 }
 int sup,n,l;array<U,4> f;
 while(B>>dec>>sup>>n>>l){
  for(auto& x:f)B>>hex>>x;
  if(sup!=31)continue;
  auto P=profile(f,5);auto [s,d]=traits(P,5);
  assert(s==31&&P.size()==n&&n<=64);
  if(__builtin_popcount(d)<2)continue;++b;
  for(int i=0;i<5;i++)if(d>>i&1)for(int j=i+1;j<5;j++)if(d>>j&1){
   vector<int> h;for(int k=0;k<5;k++)if(k!=i&&k!=j)h.push_back(k);
   do {Y.insert(shape(P,{i,j},{h[0],h[1]}));}while(next_permutation(h.begin(),h.end()));
  }
 }
 cout<<"actual dirty-exclusive support4 "<<a<<" spectra "<<X.size()<<"; actual width64 support5 orbits "<<b<<" spectra "<<Y.size()<<endl;
 map<Pair,int> types;vector<Pair> keys;vector<Shape> P;
 for(auto& y:Y){
  Shape row;
  for(auto&[t,k]:y){
   if(!types.contains(t)){types[t]=keys.size();keys.push_back(t);}
   row.atom.emplace_back(types[t],k);
  }
  P.push_back(row);
 }
 int min=1024;uint64_t tested=0,low=0;
 for(auto& x:X){
  vector<int> cost;
  for(auto&[s,t]:keys){
   int e=0;for(auto&[uv,k]:x)e+=k*__builtin_popcountll(conv(uv.first,t)|conv(uv.second,s));
   cost.push_back(e);
  }
  for(auto& y:P){
   int d=0;for(auto [i,k]:y.atom)d+=k*cost[i];
   ++tested;min=std::min(d,min);low+=d<=256;
  }
 }
 cout<<"right fibre types "<<keys.size()<<" spectrum comparisons "<<tested<<" min exact "<<min<<" narrow "<<low<<endl;
}
