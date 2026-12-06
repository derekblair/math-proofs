#include "packed.cpp"
#include <map>
#include <set>
#include <tuple>
struct Head{uint32_t low;uint8_t scalar,cut;auto operator<=>(Head const&)const=default;};
struct End{uint32_t low;uint8_t a,b,x,y,xy;auto operator<=>(End const&)const=default;};
int bitHi(int z,int i){
 int s=0;
 for(int j=0;j<5;j++)s^=(z>>(2*j+1))&1;
 return i<5?((z>>(2*i+1))&1):s;
}
int low(int z){
 int a=0;for(int j=0;j<5;j++)a|=((z>>(2*j))&1)<<j;return a;
}
uint32_t xorprod(uint32_t a,uint32_t b){
 uint32_t v=0;
 for(;a;a&=a-1)for(uint32_t c=b;c;c&=c-1)v|=1u<<(countr_zero(a)^countr_zero(c));
 return v;
}
uint32_t swaplow(uint32_t a){
 uint32_t b=0;
 for(;a;a&=a-1){int z=countr_zero(a),d=(z^(z>>1))&1;b|=1u<<(z^(3*d));}
 return b;
}
