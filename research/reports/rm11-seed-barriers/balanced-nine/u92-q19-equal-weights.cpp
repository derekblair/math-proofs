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
using U=uint32_t;
static U bit(int x){return 1u<<x;}
static int pc(U x){return std::popcount(x);}
template<class Fn>void spectra(U Q,int defect,const std::array<U,32>&C,Fn use){
 auto scan=[&](U W){
  if(!W){use(0,0);return;}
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
   use(F,n&bit(std::countr_zero(F))?n^F:n);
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

#include <unordered_map>
static int chi(int x,int y){return 1-2*(pc(unsigned(x&y))&1);}
int main(){
 const U Q=0x360101c8U;
 U shift=0;for(U z=Q;z;z&=z-1)shift|=bit(std::countr_zero(z)^2);
 assert(!(Q&shift));
 std::array<U,32>C{};
 for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(chi(y,x)<0)C[y]|=bit(x);
 int A[32]{};for(int y=0;y<32;y++)for(int x:{0,1,2,2,2,2,4,5,8,16})A[y]+=chi(x,y);
 auto valid=[&](U core,U extra){
  for(int y=1;y<32;y++){
   int u=17-2*pc(core&C[y])+2*(2-2*pc(extra&C[y]));
   if(abs(u)+abs(A[y])>11)return false;
  }
  return true;
 };
 std::map<U,std::set<U>> clean;
 spectra(Q,0,C,[&](U f,U n){if(pc(f)==18)clean[f].insert(n);});
 assert(clean.size()==32);
 uint64_t cleanPair=0;
 int minDistance=64;
 for(auto&[f,v]:clean){
  assert(v.size()==1);
  for(auto&[g,_]:clean)if(f<g){
   minDistance=std::min(minDistance,pc(f^g));
   if(pc(f^g)==2&&valid(f&g,f^g))cleanPair++;
  }
 }
 assert(!cleanPair);
 printf("clean masks %zu each one phase; minimum distance %d; compatible distinct clean pairs %llu\n",
  clean.size(),minDistance,(unsigned long long)cleanPair);
 std::unordered_map<U,std::vector<U>> D;
 spectra(Q,3,C,[&](U f,U n){if(pc(f)==18)D[f].push_back(n);});
 uint64_t layouts=0,allowed=0,support=0,matches=0,pairs=0;
 for(auto &[f,V]:D){
  for(U u=f;u;u&=u-1)for(U v=~f;v;v&=v-1){
   U g=f^(u&-u)^(v&-v);if(g<=f)continue;
   auto it=D.find(g);if(it==D.end())continue;
   support++;
   U b=f&g;
   if(!valid(b,f^g))continue;
   allowed++;layouts++;
   U coreBit=b&-b;
   auto can=[&](U n){n&=b;return n&coreBit?n^b:n;};
   const auto&W=it->second;
   std::set<U>S;
   for(size_t i=0;i<V.size();i++)for(size_t j=0;j<=i;j++){pairs++;S.insert(can(V[i]^V[j]));}
   for(size_t i=0;i<W.size();i++)for(size_t j=0;j<=i;j++){
    pairs++;if(S.contains(can(W[i]^W[j]^C[2])))matches++;
   }
  }
 }
 printf("cost-three source masks %zu; common layouts %llu; unsigned layouts %llu; phase-pair work %llu; matches %llu\n",
  D.size(),(unsigned long long)support,(unsigned long long)allowed,(unsigned long long)pairs,(unsigned long long)matches);
 assert(!matches);
}
