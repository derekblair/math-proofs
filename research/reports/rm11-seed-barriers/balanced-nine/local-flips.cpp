#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
using Mask=std::array<std::uint64_t,5>;
std::array<Mask,512> negative{};
Mask operator&(const Mask& a,const Mask& b){
    Mask m{};
    for(unsigned k=0;k<5;k++)m[k]=a[k]&b[k];
    return m;
}
bool empty(const Mask& m){return (m[0]|m[1]|m[2]|m[3]|m[4])==0;}
bool empty_meet(const Mask& a,const Mask& b){
    for(unsigned i=0;i<5;i++)if(a[i]&b[i])return false;
    return true;
}
bool good_quad(int a,int b,int c,int d){
    return empty_meet(negative[a]&negative[b]&negative[c],negative[d]);
}
bool good_triple(int a,int b,int c){
    return empty_meet(negative[a]&negative[b],negative[c]);
}
std::array<int,512> signs{},W{};
long long ok3=0,ok4=0,ok5=0,ok6=0,bal4=0,bal6=0,bad_secondary=0, legal4=0,legal6=0, mixed4=0,mixed6=0;
template<size_t N>
void score(const std::array<int,N>& xs,long long& bal){
    int maxw=0,zero=0;
    for(unsigned a=0;a<512;a++){
        int w=W[a];
        for(unsigned x:xs)w-=2*((std::popcount(x&a)%2)?-signs[x]:signs[x]);
        maxw=std::max(maxw,std::abs(w));zero+=!w;
    }
    if(maxw>28){++bad_secondary;return;}
    int xor_sum=0;for(int x:xs)xor_sum^=x;
    if constexpr(N==4){++legal4;mixed4+=!!xor_sum;}else{++legal6;mixed6+=!!xor_sum;}
    if(zero){++bal;for(auto x:xs)std::printf("%d ",x);puts("=> balanced after modulation");}
}
void scan4(){
  for(int a=0;a<512;a++)for(int b=a+1;b<512;b++){
    auto m=negative[a]&negative[b];
    for(int c=b+1;c<512;c++)if(empty_meet(m,negative[c])){
      ++ok3;
      auto u=negative[a]&negative[c],v=negative[b]&negative[c];
      for(int d=c+1;d<512;d++)if(empty_meet(m,negative[d])&&empty_meet(u,negative[d])&&empty_meet(v,negative[d])){
         ++ok4;score(std::array<int,4>{a,b,c,d},bal4);
      }
    }
  }
}
void scan6(){
  for(int a=0;a<512;a++)for(int b=a+1;b<512;b++){
    auto m=negative[a]&negative[b];
    for(int c=b+1;c<512;c++){
      const auto r=m&negative[c];
      for(int d=c+1;d<512;d++)if(empty_meet(r,negative[d])){
       auto forbidden=(negative[a]&negative[b]&negative[c]);
       const auto s=negative[a]&negative[b]&negative[d];
       const auto t=negative[a]&negative[c]&negative[d];
       const auto u=negative[b]&negative[c]&negative[d];
       for(int k=0;k<5;k++)forbidden[k]|=s[k]|t[k]|u[k];
       for(int e=d+1;e<512;e++)if(empty_meet(forbidden,negative[e])){
        ++ok5;
        auto ban=forbidden;
        const auto allow_pair=negative[e]&(negative[a]&negative[b]);
        const auto q=negative[e]&negative[a]&negative[c];
        const auto w=negative[e]&negative[a]&negative[d];
        const auto x=negative[e]&negative[b]&negative[c];
        const auto y=negative[e]&negative[b]&negative[d];
        const auto z=negative[e]&negative[c]&negative[d];
        for(int k=0;k<5;k++)ban[k]|=allow_pair[k]|q[k]|w[k]|x[k]|y[k]|z[k];
        for(int f=e+1;f<512;f++)if(empty_meet(ban,negative[f])){
          ++ok6;score(std::array<int,6>{a,b,c,d,e,f},bal6);
        }
       }
      }
    }
  }
}
int main(int c,char** v){
    assert(c==3||c==4);std::ifstream in(v[1]);assert(in);
    int id=std::stoi(v[2]);assert(0<=id&&id<5);
    std::string h;for(int k=0;k<=id;k++){in>>h;assert(in);}
    assert(h.size()==128);
    for(unsigned x=0;x<512;x++){
        int digit=h[x/4]<='9'?h[x/4]-'0':h[x/4]-'A'+10;
        signs[x]=1-2*((digit>>(3-x%4))&1);
    }
    int n=0;
    for(unsigned a=0;a<512;a++){
        for(unsigned x=0;x<512;x++)W[a]+=((std::popcount(x&a)%2)?-signs[x]:signs[x]);
        if(std::abs(W[a])!=28)continue;
        for(unsigned x=0;x<512;x++)
            if(((std::popcount(x&a)%2)?-signs[x]:signs[x])*W[a]<0)negative[x][n/64]|=std::uint64_t(1)<<(n%64);
        ++n;
    }
    scan4();
    std::printf("%d: acceptable triples %lld; four-flip candidates %lld; balanced %lld\n",id,ok3,ok4,bal4);
    std::printf("legal4 %lld mixed-mod8 %lld\n",legal4,mixed4);std::fflush(stdout);
    if(c==4){scan6();std::printf("%d: acceptable five-prefixes %lld; six-flip candidates %lld; balanced %lld; secondary failures %lld\n",id,ok5,ok6,bal6,bad_secondary);std::printf("legal6 %lld mixed-mod8 %lld\n",legal6,mixed6);}
}
