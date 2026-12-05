#include <array>
#include <algorithm>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
using U=uint32_t;
static U bit(int x){return 1u<<x;}
static int pc(U x){return std::popcount(x);}
template<class Fn>void spectra(U Q,int defect,const std::array<U,32>&C,Fn use){
 auto scan=[&](U W){
  if(!W)return;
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
int main(){
 U J=0,K=bit(0)|bit(31);
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)J|=bit((i==5?0:1<<i)^(j==5?0:1<<j));
 assert(pc(J)==15);
 std::array<U,32>C{};for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(std::popcount(unsigned(x&y))&1)C[y]|=bit(x);
 using Dict=std::map<U,std::set<U>>;
 Dict main,other;
 spectra(J,0,C,[&](U f,U n){if(pc(f)==21)main[f].insert(n);});
 uint64_t phases=0,total=0,shared=0,found=0;
 spectra(K,4,C,[&](U f,U n){
  if(pc(f)==21){total++;if(main.contains(f))other[f].insert(n);}
 });
 for(auto&[f,v]:main){
  phases+=v.size();
  auto q=other.find(f);if(q==other.end())continue;
  shared++;auto&p=q->second;
  for(U n:v)for(U z:p)for(U r:p)if(p.contains(n^z^r))found++;
 }
 printf("principal shapes %zu phases %llu peripheral size21 rows %llu shared %llu four-way compatible %llu\n",
 main.size(),(unsigned long long)phases,(unsigned long long)total,(unsigned long long)shared,(unsigned long long)found);
}
