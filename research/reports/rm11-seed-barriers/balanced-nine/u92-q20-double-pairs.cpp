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
using D=std::unordered_map<U,std::vector<U>>;
int main(){
 const U Q=0x360101c8U;
 U shift=0;for(U z=Q;z;z&=z-1)shift|=bit(std::countr_zero(z)^2);
 assert(!(Q&shift));
 std::array<U,32>C{};
 for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(chi(y,x)<0)C[y]|=bit(x);
 int A[32]{};
 for(int y=0;y<32;y++)for(int x:{0,1,2,2,2,2,4,5,8,16})A[y]+=chi(x,y);
 auto valid=[&](U g,int j){
  for(int y=1;y<32;y++){
   int u=20-2*pc(g&C[y])+chi(j,y);
   if(abs(u)+abs(A[y])>11)return false;
  }
  return true;
 };
 D cheap20,cheap19,exp20;
 spectra(Q,1,C,[&](U f,U n){if(pc(f)==20)cheap20[f].push_back(n);});
 assert(cheap20.size()==4224);
 for(auto&[f,v]:cheap20)assert(v.size()==1);
 spectra(Q,2,C,[&](U f,U n){if(pc(f)==19)cheap19[f].push_back(n);});
 auto norm=[](U n,U g){n&=g;return n&(g&-g)?n^g:n;};
 uint64_t nontriv=0,shape=0,phases=0,checks=0,match=0;
 std::map<std::pair<U,U>,std::set<U>> need;
 std::set<U>target;
 for(auto&[g,v]:cheap19){
  assert(std::set<U>(v.begin(),v.end()).size()==v.size());
  if(v.size()<2)continue;
  nontriv++;
  for(U z=~g;z;z&=z-1){
   U x=z&-z,F=g|x;
   if(!valid(F,std::countr_zero(x)))continue;
   shape++;auto &K=need[{F,g}];target.insert(F);
   for(size_t i=0;i<v.size();i++)for(size_t j=0;j<i;j++)
    K.insert(norm(v[i]^v[j]^C[2],g));
  }
 }
 spectra(Q,4,C,[&](U f,U n){if(pc(f)==20&&target.contains(f)){phases++;exp20[f].push_back(n);}});
 for(auto&[pair,K]:need){
  auto [F,g]=pair;
  auto t=exp20.find(F);if(t==exp20.end())continue;
  auto &v=t->second;
  for(size_t i=0;i<v.size();i++)for(size_t j=0;j<=i;j++){
   checks++;if(K.contains(norm(v[i]^v[j],g)))match++;
  }
 }
 printf("unique cost-one weight-20 masks %zu; cost-two weight-19 masks %zu; repeated phase masks %llu; compatible layout candidates %llu; requested weight-20 masks %zu; cost-four phases %llu; pairs checked %llu; compatible signings %llu\n",
 cheap20.size(),cheap19.size(),(unsigned long long)nontriv,(unsigned long long)shape,target.size(),
 (unsigned long long)phases,(unsigned long long)checks,(unsigned long long)match);
 assert(!match);
}
