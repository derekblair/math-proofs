#include <array>
#include <algorithm>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
#include <unordered_set>
#include <cstdlib>
#include <numeric>
#include <type_traits>
using U=uint32_t;
static U bit(int x){return 1u<<x;}
static int pc(U x){return std::popcount(x);}
template<class Fn>void spectra(U Q,int defect,const std::array<U,32>&C,Fn use){
 auto scan=[&](U W){
  if(!W){if constexpr(std::is_invocable_v<Fn,U,U,U>)use(0,0,0);else use(0,0);return;}
  std::vector<int>X;for(U s=W;s;s&=s-1)X.push_back(std::countr_zero(s));
  U p=0,n=0,ng=0;
  for(int x=0;x<32;x++){
   int w=((pc(W)-2*pc(W&C[x]))%3+3)%3;
   if(w==1)p|=bit(x);
   if(w==2)n|=bit(x);
  }
  for(unsigned i=0;i<(1u<<(X.size()-1));i++){
   if(i){
    int x=X[1+std::countr_zero(i)];U t=bit(x),m=ng&t?~C[x]:C[x],s=~m,z=~(p|n);
    U pp=(z&s)|(n&m),nn=(z&m)|(p&s);p=pp;n=nn;ng^=t;
   }
   U F=p|n;if(!F)continue;
   U v=n&bit(std::countr_zero(F))?n^F:n;
   if constexpr(std::is_invocable_v<Fn,U,U,U>)use(F,v,ng);else use(F,v);
  }
 };
 for(U base=Q;;base=(base-1)&Q){
  int e=defect-2*(pc(Q)-pc(base));
  if(e>=0){
   auto go=[&](auto&&self,U rem,int n,U s)->void{
    if(!n){scan(s);return;}
    while(pc(rem)>=n){U x=rem&-rem;rem^=x;self(self,rem,n-1,s|x);}
   };
   go(go,~Q,e,base);
  }
  if(!base)break;
 }
}

static bool translates_not_smaller(U f,U bound){
 const U lo[5]{0x55555555U,0x33333333U,0x0f0f0f0fU,0x00ff00ffU,0x0000ffffU};
 if(f<bound)return false;
 U labels[32]{f};
 for(int i=0;i<5;i++)for(int j=0;j<(1<<i);j++){
  U v=labels[j];unsigned n=1u<<i;
  labels[j+n]=((v&lo[i])<<n)|((v&~lo[i])>>n);
  if(labels[j+n]<bound)return false;
 }
 return true;
}
static std::vector<std::array<int,32>> group;
static bool canonical_translate(U f){
 if(!translates_not_smaller(f,f))return false;
 for(size_t i=1;i<std::size(group);i++){
  U g=0;for(U t=f;t;t&=t-1)g|=bit(group[i][std::countr_zero(t)]);
  if(!translates_not_smaller(g,f))return false;
 }
 return true;
}
using V=std::vector<U>;using A=std::array<int,4>;using Set=std::unordered_set<U>;
using Count=uint64_t;
using Counts=std::array<Count,5>;
static Count choose(unsigned n,unsigned k){
 if(k>n)return 0;
 Count r=1;for(unsigned i=1;i<=k;i++)r=r*(n-i+1)/i;
 return r;
}
// Number of normalized signed spectra; use this only for enumeration order.
static Count effort(int m,int k){
 Count r=0;
 for(int z=0;z<=m&&2*z<=k;z++){
  int a=k-2*z;if(a>32-m)continue;
  int n=m-z+a;
  r+=choose(m,z)*choose(32-m,a)*(Count(1)<<std::max(0,n-1));
 }
 return r;
}
#include <unordered_map>
static int chi(int x,int y){return 1-2*(pc(unsigned(x&y))&1);}
int main(int argc,char**argv){
 assert(argc==2);
 FILE* in=fopen(argv[1],"r");assert(in);
 unsigned H,Q,Q1,Q2;
 assert(fscanf(in,"%x %x %x %x",&H,&Q,&Q1,&Q2)==4&&Q==Q1&&Q==Q2);
 int omega=0;
 for(int x,i=0;i<4;i++){assert(fscanf(in,"%d",&x)==1);omega^=x;}
 int a[32]{};for(int x,i=0;i<10;i++){
  assert(fscanf(in,"%d",&x)==1);
  for(int y=0;y<32;y++)a[y]+=chi(x>>2,y);
 }
 fclose(in);
 std::array<U,32>C{};for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(chi(x,y)<0)C[y]|=bit(x);
 std::map<U,V> clean,rest;
 spectra(H,0,C,[&](U f,U n){if(pc(f)==21)clean[f].push_back(n);});
 std::set<U>keep;
 for(auto &[f,_]:clean){
  bool ok=true;for(int y=1;y<32;y++)if(abs(21-2*pc(f&C[y]))+abs(a[y])>11){ok=false;break;}
  if(ok)keep.insert(f);
 }
 uint64_t tried=0,hit=0;
 if(!keep.empty())spectra(Q,4,C,[&](U f,U n){if(keep.contains(f))rest[f].push_back(n);});
 for(auto &[f,V]:rest){
  auto norm=[&](U g){g&=f;return g&(f&-f)?g^f:g;};
  std::set<U>S;
  for(size_t i=0;i<V.size();i++)for(size_t j=0;j<=i;j++)S.insert(norm(V[i]^V[j]));
  for(U z:clean.at(f))for(U n:V){tried++;if(S.contains(norm(z^n^C[omega])))hit++;}
 }
 printf("clean masks %zu; unsigned masks %zu; phase trials %llu; matches %llu\n",
  clean.size(),keep.size(),(unsigned long long)tried,(unsigned long long)hit);
 assert(!hit);
}
