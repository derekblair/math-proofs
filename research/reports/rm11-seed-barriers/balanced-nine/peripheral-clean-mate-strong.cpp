#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <map>
using U=uint32_t;
static U bit(int x){return 1u<<x;}
static int c(U x){return std::popcount(x);}
int main(){
 std::array<U,32> C{};
 for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(std::popcount(unsigned(x&y))&1)C[y]|=bit(x);
 U even=~C[31];
 for(int d=0;d<=6;d++){
  uint64_t tested=0,viable=0;int best=-32;std::map<std::pair<int,int>,uint64_t> H;
  auto scan=[&](U W) {
   if(!W){tested++;best=std::max(best,0);return;}
   std::vector<int> x;
   for(U h=W;h;h&=h-1)x.push_back(std::countr_zero(h));
   U p=0,n=0,neg=0;
   for(int y=0;y<32;y++){
    int s=(c(W)-2*c(W&C[y]))%3;
    if(s==1||s==-2)p|=bit(y);
    if(s==2||s==-1)n|=bit(y);
   }
   for(unsigned i=0;i<(1u<<(x.size()-1));i++){
    if(i){
     int z=x[1+std::countr_zero(i)];U flip=bit(z);
     U minus=neg&flip?~C[z]:C[z],plus=~minus,zero=~(p|n);
     U np=(zero&plus)|(n&minus),nn=(zero&minus)|(p&plus);
     p=np;n=nn;neg^=flip;
    }
    U T=p|n;int in=c(T&even),out=c(T&~even);
    if(32-in+2*out<=21){viable++;H[{in,out}]++;}
    best=std::max(best,in-2*out);
    tested++;
   }
  };
  for(int a=0;a<4;a++){
   int rem=d-2*(2-std::popcount(unsigned(a)));
   if(rem<0)continue;
   U start=(a&1?bit(0):0)|(a&2?bit(31):0);
   auto go=[&](auto&&self,int x,int left,U cur)->void{
    if(!left){scan(cur);return;}
    for(;x<=31-left;x++)self(self,x+1,left-1,cur|bit(x));
   };
   go(go,1,rem,start);
  }
  printf("cost %d tested %llu clean-compatible %llu max imbalance %d\n",d,(unsigned long long)tested,(unsigned long long)viable,best);for(auto[k,n]:H)printf("  inside %d outside %d count %llu\n",k.first,k.second,(unsigned long long)n);fflush(stdout);
 }
}
