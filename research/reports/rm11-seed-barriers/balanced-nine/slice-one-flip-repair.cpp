// Search all translations of all pairs of the extracted 8-variable magnitude
// spectra. A Walsh zero in a feasible pair immediately gives a balanced
// nine-variable function by output modulation at the zero frequency.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <map>
#include <string>
#include <vector>

using Bits=std::array<std::uint64_t,4>;
const Bits full={~0ull,~0ull,~0ull,~0ull};
bool contains(Bits b,unsigned x){return b[x/64]>>(x%64)&1u;}
void intersect(Bits& a,const Bits& b){for(int i=0;i<4;i++)a[i]&=b[i];}
bool empty(const Bits& a){return !(a[0]|a[1]|a[2]|a[3]);}
using Spec=std::array<unsigned char,256>;
struct Slice{
 Spec w; std::array<unsigned char,256> order{};
 std::array<std::vector<unsigned char>,33> below;
 std::array<Bits,256> down{};
 int seed,normal,side;
};
int main(int argc,char** argv){
 assert(argc==2);std::ifstream in(argv[1]);assert(in);
 std::vector<Slice> slices;
 std::map<Spec,int> unique;
 for(int i=0;i<5;i++){
  std::string h;in>>h;assert(h.size()==128);
  int signs[512];
  for(int x=0;x<512;x++){
   const char c=h[x/4];const int z=c<='9'?c-'0':c-'A'+10;
   signs[x]=(z>>(3-x%4)&1)?-1:1;
  }
  for(unsigned a=1;a<512;a++){
   const unsigned e=std::bit_floor(a);
   for(int k=0;k<2;k++){
    int w[256]={};
    for(unsigned j=0;j<256;j++){
     const unsigned perm=(j&(e-1))|((j&~(e-1))<<1);
     w[j]=signs[perm^((k^(std::popcount(perm&a)&1))?e:0)];
    }
    int sig[256];std::copy(w,w+256,sig);
    for(int b=1;b<256;b*=2)for(int j=0;j<256;j+=b*2)for(int x=j;x<j+b;x++){
      const int u=w[x],v=w[x+b];w[x]=u+v;w[x+b]=u-v;
    }
    Spec abs{};
    for(int j=0;j<256;j++){assert(std::abs(w[j])<=28&&w[j]%4==0);abs[j]=std::abs(w[j]);}
    if(!unique.emplace(abs,slices.size()).second)continue;
    Slice s{};s.w=abs;s.seed=i;s.normal=a;s.side=k;
    for(int x=0;x<256;x++) s.order[x]=x;
    std::stable_sort(s.order.begin(),s.order.end(),[&](auto x,auto y){return abs[x]>abs[y];});
    for(int x=0;x<256;x++)for(unsigned z=abs[x];z<=32;z++)s.below[z].push_back(x);
    for(unsigned f=0;f<256;f++)for(unsigned x=0;x<256;x++)
      if((std::popcount(f&x)%2?-sig[x]:sig[x])*w[f]>0)s.down[f][x/64]|=1ull<<(x%64);
    slices.push_back(std::move(s));
   }
  }
 }
 std::printf("unique magnitude slices %zu\n",slices.size());std::fflush(stdout);
 long long pairs=0,translations=0,ready=0,feasible=0,balanced=0,pruned=0;
 for(unsigned i=0;i<slices.size();i++){
  if(i%250==0){std::fprintf(stderr,"%u %lld ready %lld pruned %lld feasible %lld balanced\n",i,ready,pruned,feasible,balanced);}
  const auto& a=slices[i];
  const int peak=a.order[0],lim=32-a.w[peak];
  for(unsigned j=i;j<slices.size();j++){
   const auto& b=slices[j];
   if(a.w[0]%4!=b.w[0]%4)continue;
   ++pairs;
   for(unsigned x:b.below[lim]){
    const unsigned u=x^peak;
    ++translations;
    std::array<unsigned char,256> boundary{};
    int n=0;
    Bits ay=full,by=full;
    bool ok=true;
    for(int k=0;k<256;k++){
     unsigned f=a.order[k],g=f^u;
     int sum=a.w[f]+b.w[g];
     if(sum>32){ok=false;break;}
     if(sum==32){
       intersect(ay,a.down[f]);intersect(by,b.down[g]);
       if(empty(ay)||empty(by)){++pruned;ok=false;break;}
     }else if(sum==28)boundary[n++]=f;
    }
    if(!ok)continue;
    ++ready;
    for(int wx=0;wx<4;wx++)for(auto ax=ay[wx];ax;ax&=ax-1){
     const int p=64*wx+std::countr_zero(ax);
     auto ys=by;
     for(int k=0;k<n;k++){
       unsigned f=boundary[k];
       if(!contains(a.down[f],p))intersect(ys,b.down[f^u]);
       if(empty(ys))break;
     }
     for(int wy=0;wy<4;wy++)for(auto yy=ys[wy];yy;yy&=yy-1){
       const int q=64*wy+std::countr_zero(yy);
       ++feasible;
       for(unsigned f=0;f<256;f++){
        int A=int(a.w[f])+(contains(a.down[f],p)?-2:2);
        int B=int(b.w[f^u])+(contains(b.down[f^u],q)?-2:2);
        assert(A+B<=28);
        if(A!=B)continue;
        ++balanced;
        std::printf("BALANCED %d %d %d flip=%d / %d %d %d flip=%d shift=%u freq=%u\n",
          a.seed,a.normal,a.side,p,b.seed,b.normal,b.side,q,u,f);
        std::fflush(stdout);
        return 0;
       }
     }
    }
   }
  }
 }
 std::printf("pairs %lld translations %lld early repair failures %lld ready %lld feasible %lld balanced %lld\n",
   pairs,translations,pruned,ready,feasible,balanced);
}
