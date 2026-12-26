#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <cstdlib>
using U=uint32_t;
U bit(int x){return 1u<<x;}
int pc(U x){return std::popcount(x);}
int main(int argc,char**argv){
 assert(argc==2);
 U Q=std::atoi(argv[1])?0xd5505002U:0x80040446U;
 std::array<U,32>C{};for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(std::popcount(unsigned(x&y))&1)C[y]|=bit(x);
 for(int d=0;d<=4;d++){
  std::array<uint64_t,33> H{};
  auto scan=[&](U W){
   std::vector<int>X;
   for(U w=W;w;w&=w-1)X.push_back(std::countr_zero(w));
   U p=0,n=0,ng=0;
   for(int x=0;x<32;x++){
    int w=((pc(W)-2*pc(W&C[x]))%3+3)%3;
    if(w==1)p|=bit(x);
    if(w==2)n|=bit(x);
   }
   for(unsigned i=0;i<(1u<<(X.size()-1));i++){
    if(i){
     int x=X[1+std::countr_zero(i)];U t=bit(x);
     U m=ng&t?~C[x]:C[x],s=~m,z=~(p|n);
     U pp=(z&s)|(n&m),nn=(z&m)|(p&s);p=pp;n=nn;ng^=t;
    }
    H[pc(p|n)]++;
   }
  };
  for(U base=Q;;base=(base-1)&Q){
   int extra=d-2*(pc(Q)-pc(base));
   if(extra>=0){
    auto go=[&](auto&&self,U rem,int need,U s)->void{
     if(!need){scan(s);return;}
     while(pc(rem)>=need){U x=rem&-rem;rem^=x;self(self,rem,need-1,s|x);}
    };
    go(go,~Q,extra,base);
   }
   if(!base)break;
  }
  printf("cost %d ",d);for(int k=0;k<=32;k++)if(H[k])printf("%d:%llu ",k,(unsigned long long)H[k]);puts("");
 }
}
