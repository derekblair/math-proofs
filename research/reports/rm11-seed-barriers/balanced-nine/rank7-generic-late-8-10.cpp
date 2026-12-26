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
using Dict=std::unordered_map<U,V>;
static int chi(int x,int y){return 1-2*(pc(unsigned(x&y))&1);}
int main(int argc,char**argv){
 assert(argc==3);int mode=atoi(argv[2]);assert(mode>=0&&mode<=2);
 FILE* in=fopen(argv[1],"r");assert(in);unsigned H,Q,Q1,Q2;
 assert(fscanf(in,"%x %x %x %x",&H,&Q,&Q1,&Q2)==4&&Q==Q1&&Q==Q2);
 int sh[4],om=0;for(int &j:sh){assert(fscanf(in,"%d",&j)==1);om^=j;}
 int A[32]{};
 for(int i=0,x;i<10;i++){assert(fscanf(in,"%d",&x)==1);for(int y=0;y<32;y++)A[y]+=chi(x>>2,y);}
 unsigned ng=0;assert(fscanf(in,"%u",&ng)==1);group.resize(ng);
 for(auto&v:group)for(int &i:v)assert(fscanf(in,"%d",&i)==1);
 fclose(in);
 std::array<U,32>C{};for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(chi(x,y)<0)C[y]|=bit(x);
 U omega=C[om];
 auto norm=[](U z,U f){z&=f;return z&(f&-f)?z^f:z;};
 auto check=[&](U f,U extra,int mult){
  for(int y=1;y<32;y++){
   int b=pc(f)-2*pc(f&C[y])+mult*(pc(extra)-2*pc(extra&C[y]));
   if(abs(b)+abs(A[y])>11)return false;
  }
  return true;
 };
 auto fill=[&](U target,int w,int d,Dict &D,const std::set<U>* allow=nullptr){
  if(allow&&allow->empty())return;
  spectra(target,d,C,[&](U f,U n){if(pc(f)==w&&(!allow||allow->contains(f)))D[f].push_back(n);});
 };
 auto cost=[&](U f,U signs,U Q){
  U s=0;for(int y=0;y<32;y++)if((pc(f)-2*pc(f&(signs^C[y])))%3)s|=bit(y);
  return pc(s&~Q)+2*pc(Q&~s);
 };
 Dict first,second,third;
 uint64_t candidates=0,trials=0,hits=0;
 std::set<std::pair<U,U>> layouts;
 std::set<U> anchorNeed,otherNeed;
 if(mode==0){
  fill(H,18,0,first);
  for(auto&[G,_]:first)if(canonical_translate(G))for(U x=~G;x;x&=x-1){
   U b=x&-x,F=G|b;if(check(F,b,2)){layouts.insert({F,G});otherNeed.insert(F);}
  }
  fill(Q,19,4,second,&otherNeed);
  for(auto[F,G]:layouts){
   auto it=second.find(F);if(it==second.end())continue;
   auto& V=it->second;
   std::set<U> pairs;
   for(size_t i=0;i<V.size();i++)for(size_t j=0;j<=i;j++)
    pairs.insert(norm(V[i]^V[j],G));
   for(U z:first.at(G))for(U n:V){trials++;if(pairs.contains(norm(z^n^omega,G)))hits++;}
  }
 }else if(mode==1){
  fill(Q,17,3,first);
  for(auto&[G,_]:first)if(canonical_translate(G))for(U x=~G;x;x&=x-1){
   U b=x&-x,F=G|b;
   if(check(F,b,3)){layouts.insert({F,G});anchorNeed.insert(F);}
  }
  fill(H,18,3,second,&anchorNeed);
  for(auto[F,G]:layouts){
   auto it=second.find(F);if(it==second.end())continue;
   auto &V=first.at(G);
   std::set<U> pairs;
   for(size_t i=0;i<V.size();i++)for(size_t j=0;j<=i;j++)pairs.insert(norm(V[i]^V[j],G));
   for(U z:it->second)for(U n:V){trials++;if(pairs.contains(norm(z^n^omega,G)))hits++;}
  }
 }else{
  fill(Q,18,2,first);
  // If the two inexpensive channels share G, anchor G; otherwise use
  // the cheap partner of H on F as the anchor. H's mask is always F.
  std::set<std::pair<U,U>> split;
  for(auto &[G,V]:first)if(canonical_translate(G)){
   for(U x=G;x;x&=x-1)for(U y=~G;y;y&=y-1){
    U F=G^(x&-x)^(y&-y);
    if(!check(F|G,F^G,1))continue;
    layouts.insert({F,G});anchorNeed.insert(F);
    if(first.contains(F)){split.insert({G,F});anchorNeed.insert(G);}
   }
  }
  fill(H,18,3,second,&anchorNeed);
  std::set<U>want;
  for(auto[F,G]:layouts)if(second.contains(F))want.insert(F);
  for(auto[F,G]:split)if(second.contains(F))want.insert(G);
  fill(Q,18,5,third,&want);
  for(auto[F,G]:layouts){
   if(!second.contains(F)||!third.contains(F))continue;
   U core=F&G;
   const auto &V=first.at(G);
   std::set<U>X;
   for(size_t i=0;i<V.size();i++)for(size_t j=0;j<=i;j++)X.insert(norm(V[i]^V[j],core));
   for(U a:second.at(F))for(U b:third.at(F)){trials++;if(X.contains(norm(a^b^omega,core)))hits++;}
  }
  for(auto[F,G]:split){
   if(!second.contains(F)||!third.contains(G))continue;
   U core=F&G;std::set<U>X;
   for(U a:second.at(F))for(U b:first.at(F))X.insert(norm(a^b,core));
   for(U a:third.at(G))for(U b:first.at(G)){trials++;if(X.contains(norm(a^b^omega,core)))hits++;}
  }
  candidates=split.size();
 }
 printf("mode %d anchor masks %zu unsigned layouts %zu split %llu phase pair trials %llu matches %llu\n",
 mode,first.size(),layouts.size(),(unsigned long long)candidates,(unsigned long long)trials,(unsigned long long)hits);
 assert(!hits);
}
