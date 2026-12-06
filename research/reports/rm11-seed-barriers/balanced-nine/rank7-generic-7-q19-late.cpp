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
static int chi(int x,int y){return 1-2*(pc(unsigned(x&y))&1);}
int main(int argc,char**argv){
 assert(argc==2);FILE* in=fopen(argv[1],"r");assert(in);
 unsigned Q,q1,q2,q3;assert(fscanf(in,"%x %x %x %x",&Q,&q1,&q2,&q3)==4&&Q==q1&&Q==q2&&Q==q3);
 int omega=0;for(int x,i=0;i<4;i++){assert(fscanf(in,"%d",&x)==1);omega^=x;}
 int A[32]{};for(int x,i=0;i<10;i++){
  assert(fscanf(in,"%d",&x)==1);
  for(int y=0;y<32;y++)A[y]+=chi(x>>2,y);
 }
 int n;assert(fscanf(in,"%d",&n)==1);group.resize(n);
 for(auto&g:group)for(int&x:g)assert(fscanf(in,"%d",&x)==1);
 fclose(in);
 std::array<U,32>C{};
 for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(chi(x,y)<0)C[y]|=bit(x);
 std::vector<uint64_t> D;
 spectra(Q,3,C,[&](U f,U a){if(pc(f)==18)D.push_back((uint64_t(f)<<32)|a);});
 std::sort(D.begin(),D.end());
 auto end_mask=[&](U f){return uint64_t(f+1)<<32;};
 unsigned ct=0,anchors=0;
 uint64_t tested=0,valid=0,matched=0,parity=0;
 for(auto i=D.begin();i!=D.end();){
  U f=*i>>32;auto end=std::lower_bound(i,D.end(),end_mask(f));ct++;
  if(!canonical_translate(f)){i=end;continue;}
  anchors++;
  for(U x=f;x;x&=x-1)for(U y=~f;y;y&=y-1){
   U extra=(x&-x)|(y&-y),g=f^extra,core=f&g;
   tested++;
   bool ok=true;
   for(int k=1;k<32;k++){
    int B=17-2*pc(core&C[k])+2*(2-2*pc(extra&C[k]));
    if(abs(B)+abs(A[k])>11){ok=false;break;}
   }
   if(!ok)continue;
   valid++;auto j=std::lower_bound(D.begin(),D.end(),uint64_t(g)<<32);
   if(j==D.end()||U(*j>>32)!=g)continue;
   matched++;
   auto k=std::lower_bound(j,D.end(),end_mask(g));
   auto norm=[&](U x){x&=core;return x&(core&-core)?x^core:x;};
   std::set<U> S;
   for(auto a=i;a!=end;a++)for(auto b=i;b<=a;b++)S.insert(norm(U(*a^*b)));
   for(auto a=j;a!=k;a++)for(auto b=j;b<=a;b++)if(S.contains(norm(U(*a^*b)^C[omega])))parity++;
  }
  i=end;
 }
 printf("profiles %zu; masks %u; canonical anchors %u; tried %llu; unsigned %llu; joined %llu; parity %llu\n",
 D.size(),ct,anchors,(unsigned long long)tested,(unsigned long long)valid,(unsigned long long)matched,(unsigned long long)parity);
 assert(!parity);
}
