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

static int chi(int x,int y){return 1-2*(pc(unsigned(x&y))&1);}
int main(){
 const U Q=0x360101c8U;
 std::array<U,32>C{};
 for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(chi(y,x)<0)C[y]|=bit(x);
 int A[32]{};
 for(int y=0;y<32;y++)for(int x:{0,1,2,2,2,2,4,5,8,16})A[y]+=chi(x,y);
 auto valid=[&](U F,int special){
  for(int y=1;y<32;y++){
   int u=pc(F)-2*pc(F&C[y])+(special<0?0:chi(special,y));
   if(abs(u)+abs(A[y])>11)return false;
  }
  return true;
 };
 for(auto [w,k]:{std::pair{21,0},std::pair{20,1},std::pair{19,2}}){
  std::set<U>S;
  spectra(Q,k,C,[&](U f,U){if(pc(f)==w)S.insert(f);});
  uint64_t tried=0,live=0;
  std::set<U> far;
  std::set<std::pair<U,int>> full;
  for(U F:S){
   if(w==21){tried++;if(valid(F,-1))live++;continue;}
   for(U x=(w==20?F:~F);x;x&=x-1){
    int j=std::countr_zero(x);U G=F|bit(j);
    tried++;
    if(valid(G,j)){live++;far.insert(w==20?F^bit(j):G);full.insert({G,j});}
   }
  }
  printf("w=%d cost=%d shapes=%zu layouts=%llu unsigned=%llu opposite-masks=%zu\n",
    w,k,S.size(),(unsigned long long)tried,(unsigned long long)live,far.size());
  char filename[64];snprintf(filename,sizeof filename,"u92-q20-from-%d-shapes.txt",w);
  FILE* f=fopen(filename,"w");assert(f);
  for(auto [mask,j]:full)fprintf(f,"%08x %d\n",mask,j);
  fclose(f);
 }
}
