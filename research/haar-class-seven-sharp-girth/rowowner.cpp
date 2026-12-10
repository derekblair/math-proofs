// Fixed-height row-only certificate for the #319 Hare port graph.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using u32=uint32_t;
using u64=uint64_t;
using u128=__uint128_t;
using Row=std::array<unsigned char,7>;
constexpr u64 P=251, prime=18446744073709551557ULL;
constexpr u64 C=6364136223846793005ULL,D=1442695040888963407ULL,E=123456789;
constexpr u32 M=3u<<21,B=M/3,unset=~u32(0),singleton=100000;
constexpr std::array<int,7> w={3,5,11,17,37,67,101};
Row move(Row r,int c,bool plus){
  if(!c)return r;
  if(plus){
    for(int j=6;j>=0;j--) r[j]=(r[j]+(j?r[j-1]:1)*(c==1?1:w[j]))%251;
  }else{
    for(int j=0;j<7;j++){
      int term=(j?r[j-1]:1)*(c==1?1:w[j])%251;
      r[j]=(r[j]+251-term)%251;
    }
  }
  return r;
}
void enumerate(std::vector<u64>& out,const Row &r,int c,int depth){
  if(depth==22){
    u64 k=0;for(auto x:r)k=k*P+x;
    out.push_back(k);return;
  }
  for(int j=0;j<2;j++){
    int q=(c+1+j)%3;
    enumerate(out,move(r,q,depth%2==0),q,depth+1);
  }
}
u32 h(u64 key,u64 coefficient,u32 size){return ((u128(key)*coefficient+E)%prime)%size;}
u64 coeff(u32 d){return (u128(C)+u128(D)*d)%prime;}
void put(std::ostream& out,u32 v){
  for(int i=0;i<4;i++)out.put(char((v>>(8*i))&255));
}
int main(int argc,char** argv){
  std::vector<u64> keys;keys.reserve(M);
  for(int c=0;c<3;c++)enumerate(keys,move(Row{},c,true),c,1);
  assert(keys.size()==M);
  auto sorted=keys; std::sort(sorted.begin(),sorted.end());
  assert(std::adjacent_find(sorted.begin(),sorted.end())==sorted.end());
  std::cout<<"keys="<<M<<" collisions=0 row_coordinates=7\n"<<std::flush;
  if(argc<2)return 0;
  std::vector<u32> count(B+1),order(B),words(M),offset(B+1),cur;
  for(u64 k:keys)count[h(k,C,B)+1]++;
  for(u32 i=0;i<B;i++)offset[i+1]=offset[i]+count[i+1];
  cur=offset;
  for(u32 i=0;i<M;i++)words[cur[h(keys[i],C,B)]++]=i;
  std::iota(order.begin(),order.end(),0);
  std::stable_sort(order.begin(),order.end(),[&](u32 a,u32 b){return count[a+1]>count[b+1];});
  std::vector<u32> shift(B),slots(M,unset),pos;pos.reserve(64);
  u32 maxd=0,doubles=0,singles=0;
  for(u32 b:order){
    u32 start=offset[b],end=offset[b+1];
    if(end-start<2)break;
    ++doubles;
    bool placed=false;
    for(u32 d=0;d<singleton;d++){
      pos.clear();
      u64 c=coeff(d);
      for(u32 i=start;i<end;i++){
        u32 z=h(keys[words[i]],c,M);
        if(slots[z]!=unset||std::find(pos.begin(),pos.end(),z)!=pos.end())break;
        pos.push_back(z);
      }
      if(pos.size()==end-start){
        for(u32 i=start;i<end;i++)slots[pos[i-start]]=words[i];
        shift[b]=d; maxd=std::max(maxd,d);placed=true;break;
      }
    }
    if(!placed){std::cerr<<"No shift for bucket "<<b<<"\n";return 2;}
  }
  u32 next=0;
  for(u32 b:order)if(count[b+1]==1){
    while(next<M&&slots[next]!=unset)next++;
    assert(next<M);
    shift[b]=singleton+next;slots[next]=words[offset[b]];
    ++singles;
  }
  for(u32 i=0;i<M;i++){
    u32 d=shift[h(keys[i],C,B)];
    u32 z=d>=singleton?d-singleton:h(keys[i],coeff(d),M);
    assert(slots[z]==i);
  }
  std::ofstream out(argv[1],std::ios::binary);
  for(u32 v:shift)put(out,v);
  for(u32 v:slots)put(out,v);
  assert(out.good());
  std::cout<<"verified owner rows="<<M<<" nontrivial buckets="<<doubles<<" singletons="<<singles<<" maximum displacement="<<maxd<<"\n";
}
