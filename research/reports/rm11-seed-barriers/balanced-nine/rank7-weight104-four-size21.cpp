#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <map>
#include <set>
using U=uint32_t;
U bit(int x){return 1u<<x;}
int pc(U x){return std::popcount(x);}
int main(){
 U Q=1;for(int i=0;i<5;i++)Q|=bit(1<<i);
 std::array<U,32>C{};for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(std::popcount(unsigned(x&y))&1)C[y]|=bit(x);
 for(int d=3;d<=3;d++){
  std::map<U,std::set<U>> groups;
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
    U F=p|n;
    if(pc(F)==21){
     U neg=n;
     if(neg&bit(std::countr_zero(F)))neg^=F;
     groups[F].insert(neg);
    }
   }
  };
  for(U base=Q;;base=(base-1)&Q){
   int extra=d-2*(6-pc(base));
   if(extra>=0){
    auto go=[&](auto&&self,U rem,int need,U s)->void{
     if(!need){scan(s);return;}
     while(pc(rem)>=need){U x=rem&-rem;rem^=x;self(self,rem,need-1,s|x);}
    };
    go(go,~Q,extra,base);
   }
   if(!base)break;
  }
  uint64_t phases=0,pairs=0,matching=0;size_t maxsz=0;
  for(const auto&[F,nn]:groups){
   phases+=nn.size();maxsz=std::max(maxsz,nn.size());
   U w=F&C[31];if(w&bit(std::countr_zero(F)))w^=F;
   std::set<U> sym;
   for(U p:nn)for(U q:nn)if(p<=q)sym.insert(p^q);
   pairs+=sym.size();
   for(U v:sym)if(sym.contains(v^w)){matching++;break;}
  }
  printf("groups %zu phase rows %llu maximum list %zu pair XORs %llu matching %llu\n",
   groups.size(),(unsigned long long)phases,maxsz,(unsigned long long)pairs,(unsigned long long)matching);
  printf("cost %d ",d);for(int k=0;k<=32;k++)if(H[k])printf("%d:%llu ",k,(unsigned long long)H[k]);puts("");
 }
}
