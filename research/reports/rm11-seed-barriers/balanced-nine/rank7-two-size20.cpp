#include <cstdint>
#include <cstdlib>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <set>
#include <vector>
using U=uint32_t;
static U bit(int x){return 1u<<x;}
static int c(U x){return std::popcount(x);}
int main(){
 U Q=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)Q|=bit((i==5?0:1<<i)^(j==5?0:1<<j));
 assert(c(Q)==15);
 std::array<U,32> C{};
 for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(std::popcount(unsigned(x&y))&1)C[y]|=bit(x);
 std::array<uint64_t,33> h1{},h2{};std::set<U> stores,wanted,full20;
 uint64_t matches=0;
 for(int x=1;x<31;x++)for(int y=x+1;y<31;y++){
  U f=bit(0)|bit(31)|bit(x)|bit(y);
  std::array<int,4> ix={0,31,x,y};
  for(int j=0;j<8;j++){
   U n=0;for(int k=0;k<3;k++)if(j>>k&1)n|=bit(ix[k+1]);
   U W=0;for(int z=0;z<32;z++)if((4-2*c(f&(n^C[z])))%3)W|=bit(z);
   if(c(W)==20)full20.insert(W);
  }
 }
 for(U W:full20)for(U d=W;d;d&=d-1)wanted.insert(W^bit(std::countr_zero(d)));
 printf("possible size20 %zu, deletion shapes %zu\n",full20.size(),wanted.size());
 uint64_t controls=0;
 auto scan=[&](U W,auto &H){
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
   int k=c(p|n);
   if(i%9829==0){
    U ref=0;for(int y=0;y<32;y++)if((c(W)-2*c(W&(C[y]^neg)))%3)ref|=bit(y);
    assert(ref==(p|n));controls++;
   }
   H[k]++;
   if(k==19&&wanted.contains(p|n)){matches++;stores.insert(p|n);}
  }
 };
 for(U x=Q;x;x&=x-1)scan(Q^bit(std::countr_zero(x)),h1);
 for(U x=~Q;x;x&=x-1)for(U y=x&(x-1);y;y&=y-1)scan(Q|bit(std::countr_zero(x))|bit(std::countr_zero(y)),h2);
 auto show=[](const auto&h){for(int k=0;k<=32;k++)if(h[k])printf("%d:%llu ",k,(unsigned long long)h[k]);puts("");};
 show(h1);show(h2);
 printf("size19 masks %zu matching phases %llu controls %llu\n",stores.size(),(unsigned long long)matches,(unsigned long long)controls);
 for(U q:stores)if(std::getenv("MASKS"))printf("%08x\n",q);
}
