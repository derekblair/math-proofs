#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <random>
using U=__uint128_t;
constexpr unsigned M=32768;
const std::array<unsigned,8> rad{9,5,3,2,2,3,5,9};
std::array<unsigned,8> stride{};
std::vector<std::array<unsigned,4>> orders;
std::vector<std::array<unsigned,M>> mincode,maxcode;
std::vector<U> vol;
void init() {
  unsigned N=1;
  for(unsigned i=0;i<8;++i){stride[i]=N;N*=rad[i];}
  static_assert(sizeof(U)==16 && std::endian::native==std::endian::little);
  vol.resize(N);
  auto *f=fopen("anchor-volume-fp.bin","rb");assert(f && fread(vol.data(),sizeof(U),N,f)==N);
  assert(fgetc(f)==EOF);fclose(f);
  std::array<unsigned,4> O{0,1,2,3};
  do {orders.push_back(O);}while(std::next_permutation(O.begin(),O.end()));
  mincode.resize(24);maxcode.resize(24);
  for(unsigned k=0;k<24;++k){
    std::array<unsigned,4> pos;for(unsigned j=0;j<4;++j)pos[orders[k][j]]=j;
    for(unsigned m=1;m<M;++m) {
      unsigned sub=1+std::countr_zero(m);
      unsigned lo=4,hi=0;
      for(unsigned i=0;i<4;++i)if(sub>>i&1){lo=std::min(lo,pos[i]);hi=std::max(hi,pos[i]);}
      auto p=m&(m-1);
      mincode[k][m]=mincode[k][p]+stride[lo];
      maxcode[k][m]=maxcode[k][p]+stride[hi+4];
    }
  }
}
// Return a certified robust anchor witness using fixed-point outward error bounds.
bool anchor(unsigned L,unsigned H) {
  std::array<U,6> w{};U total=0;
  for(unsigned k=0;k<24;++k){
    U a=vol[mincode[k][H]+maxcode[k][L]];total+=a;
    auto o=orders[k];
    std::array<unsigned,4> pos;for(unsigned j=0;j<4;++j)pos[o[j]]=j;
    unsigned m=0;
    for(unsigned i=0;i<4;++i)for(unsigned j=i+1;j<4;++j,++m)if(pos[i]<pos[j])w[m]+=a;
  }
  for(auto a:w)if(3*a>=total+24 && 3*(a+12)<=2*total)return true;
  return false;
}
std::vector<unsigned> representatives() {
  std::array<bool,M> done{};
  std::vector<unsigned> out;
  std::array<std::array<unsigned,16>,24> maps{};
  for(unsigned k=0;k<24;++k)for(unsigned t=1;t<16;++t) {
    unsigned y=0;
    for(unsigned i=0;i<4;++i)if(t>>i&1)y|=1u<<orders[k][i];
    maps[k][t]=1u<<(y-1);
  }
  for(unsigned u=0;u<M;++u)if(!done[u]) {
    out.push_back(u);
    for(unsigned k=0;k<24;++k){
      unsigned m=0;
      for(unsigned x=u;x;x&=x-1)m|=maps[k][1+std::countr_zero(x)];
      done[m]=true;
    }
  }
  assert(std::all_of(done.begin(),done.end(),[](bool b){return b;}));
  return out;
}
int main(int argc,char**argv){
  init();
  std::mt19937 rng(1729);
  unsigned fail=0,checked=0;
  const unsigned n=argc>1?strtoul(argv[1],nullptr,10):0;
  if (n>0) {
    for(unsigned k=0;k<n;++k){
      unsigned L=rng()%M,H=rng()%M;
      if(std::popcount(L)+std::popcount(H)<11)continue;
      ++checked;
      if(!anchor(L,H)&&++fail<=30)printf("unresolved %u %u n=%d\n",L,H,4+std::popcount(L)+std::popcount(H));
    }
  } else {
    auto r=representatives();printf("upper-mask orbit representatives %zu\n",r.size());fflush(stdout);
    unsigned groups=0;
    for(auto H:r) {
      ++groups;
      for(unsigned L=0;L<M;++L) {
        if(std::popcount(L)+std::popcount(H)<11)continue;
        ++checked;
        if(!anchor(L,H)){
          ++fail;
          if(fail<=1000000)printf("unresolved %u %u n=%d\n",L,H,4+std::popcount(L)+std::popcount(H));
        }
      }
      if(groups%200==0){printf("groups %u, pairs checked %u, not yet balanced on anchors %u\n",groups,checked,fail);fflush(stdout);}
    }
  }
  printf("pairs checked %u, no certified anchor witness %u\n",checked,fail);
}
