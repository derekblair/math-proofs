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
#include <unordered_map>
#include <cstdlib>
#include <numeric>
#include <cmath>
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
 // Spread a 16-bit quotient mask to bit positions 0,4,...,60.
static uint64_t spread(uint64_t x){
   x=(x|(x<<24))&0x000000ff000000ffULL;
   x=(x|(x<<12))&0x000f000f000f000fULL;
   x=(x|(x<<6))&0x0303030303030303ULL;
   return (x|(x<<3))&0x1111111111111111ULL;
}

static std::array<uint64_t,2> vectorInverse(const U*F,const U*N){
      std::array<uint64_t,2> bm{};
      for(unsigned t=0;t<4;t++){
       U ap=0,an=0;
       for(unsigned h=0;h<4;h++){
        U hn=F[h]&N[h];
        U hp=F[h]&~N[h];
        if(pc(h&t)&1)std::swap(hp,hn);
        const U az=~(ap|an);
        const U pp=(ap&~F[h])|(az&hp)|(an&hn);
        const U nn=(an&~F[h])|(az&hn)|(ap&hp);
        ap=pp;an=nn;
       }
       const U occ=ap|an;
       bm[0]|=spread(occ&0xffffU)<<t;
       bm[1]|=spread(occ>>16)<<t;
      }

 return bm;
}


Set build(U target,int weight,int defect,bool direct){
 U targets[1]{target};int W[1]{weight};int K[1]{defect};int j=0;
 const Set* filter=nullptr; Set storage[1];std::array<U,32>C{};
 for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(pc(x&y)&1)C[y]|=bit(x);
  const Count spatial=choose(32,W[j])*(Count(1)<<std::max(0,W[j]-1));
  if(direct){
   const U lo[5]{0x55555555U,0x33333333U,0x0f0f0f0fU,0x00ff00ffU,0x0000ffffU};
   auto rec=[&](auto&&self,U rem,int need,U m)->void{
    if(!need){
     if(!canonical_translate(m))return;
     bool have=false;
     spectra(m,0,C,[&](U g,U){
      if(pc(g&~targets[j])+2*pc(targets[j]&~g)==K[j])have=true;
     });
     if(have)for(const auto&g:group){
      U orbit[32]{};
      for(U f=m;f;f&=f-1)orbit[0]|=bit(g[std::countr_zero(f)]);
      for(int a=0;a<5;a++)for(int b=0;b<(1<<a);b++){
       U f=orbit[b];unsigned step=1u<<a;
       orbit[b+step]=((f&lo[a])<<step)|((f&~lo[a])>>step);
      }
      for(U f:orbit)storage[j].insert(f);
     }
     return;
    }
    while(pc(rem)>=need){U x=rem&-rem;rem^=x;self(self,rem,need-1,m|x);}
   };
   rec(rec,~U(0),W[j],0);
  }else spectra(targets[j],K[j],C,[&](U f,U){if(pc(f)==W[j]&&(!filter||filter->contains(f)))storage[j].insert(f);});

 return storage[0];
}
int main(){
 FILE* in=fopen("generic-18.cfg","r"); assert(in);
 U target[4];for(auto &t:target)assert(fscanf(in,"%x",&t)==1);
 int ignore=0;for(int i=0;i<14;i++)assert(fscanf(in,"%d",&ignore)==1);
 unsigned g=0;assert(fscanf(in,"%u",&g)==1&&g==144);
 group.resize(g);for(auto &p:group)for(int &x:p)assert(fscanf(in,"%d",&x)==1);
 fclose(in);
 std::array<std::array<U,3>,5> tests{{
 {target[1],5,3},{target[1],7,1},{target[0],7,5},
 {target[0],5,3},{target[0],6,3}}};
 for(auto t:tests){
  const auto a=build(t[0],int(t[1]),int(t[2]),true);
  const auto b=build(t[0],int(t[1]),int(t[2]),false);
  assert(a==b);
  printf("MATCH %08x %u %u %zu\n",t[0],t[1],t[2],a.size());fflush(stdout);
 }
 puts("VERIFIED 5 complete affine spatial-bank set comparisons");
}
