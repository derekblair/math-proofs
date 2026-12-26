#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <utility>
#include <vector>
using U=uint64_t;
int odd(unsigned x){return std::popcount(x)&1;}
int main(int argc,char**argv){
 assert(argc==2);std::ifstream f(argv[1],std::ios::binary);assert(f);
 unsigned full=0;
 for(unsigned key=0;key<32768;key++){
  U stored=0;for(int j=0;j<8;j++){int n=f.get();assert(n!=EOF);stored|=U(n)<<(8*j);}
  std::array<unsigned,6> gram{};
  std::vector<unsigned> terms;
  int k=0;
  for(unsigned b=1;b<64;b++)if(std::popcount(b)==2){
   if((key>>k)&1){
    terms.push_back(b);
    unsigned i=std::countr_zero(b),j=std::bit_width(b)-1;
    gram[i]^=1u<<j;gram[j]^=1u<<i;
   }
   ++k;
  }
  auto Q=[&](unsigned x){int q=0;for(unsigned m:terms)q^=(x&m)==m;return q;};
  auto B=[&](unsigned x,unsigned y){unsigned v=0;for(unsigned i=0;i<6;i++)if(x>>i&1)v^=gram[i];return odd(v&y);};
  std::vector<unsigned> bs{1,2,4,8,16,32};
  std::vector<std::pair<unsigned,unsigned>> planes;
  while(!bs.empty()){
   int i=-1,j=-1;
   for(unsigned a=0;a<bs.size()&&i<0;a++)for(unsigned b=a+1;b<bs.size();b++)
    if(B(bs[a],bs[b])){i=a;j=b;break;}
   if(i<0)break;
   unsigned u=bs[i],v=bs[j];assert(B(u,v));
   std::vector<unsigned> orth;
   for(unsigned a=0;a<bs.size();a++)if(int(a)!=i&&int(a)!=j){
    unsigned x=bs[a];
    unsigned z=x^(B(x,v)?u:0)^(B(x,u)?v:0);assert(!B(z,u)&&!B(z,v));orth.push_back(z);
   }
   planes.emplace_back(u,v);bs=std::move(orth);
  }
  U checked=0;
  if(planes.size()==3){
   ++full;
   for(unsigned r=0;r<64;r++){
    int sign=0;
    for(auto [u,v]:planes)sign^=(Q(u)^odd(r&u))&(Q(v)^odd(r&v));
    checked|=U(sign)<<r;
   }
   assert(checked);
  }
  assert(stored==checked);
 }
 assert(f.get()==EOF);
 std::cout<<"Quadratic table: all 32768 entries and "<<full*64ull<<" bent Walsh signs agree with symplectic verification.\n";
}
