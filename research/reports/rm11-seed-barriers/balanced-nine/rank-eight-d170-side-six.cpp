#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <set>
#include <vector>
void H(std::array<int,16>& v){
 for(int d=1;d<16;d*=2)for(int b=0;b<16;b+=2*d)for(int x=b;x<b+d;x++){
    int A=v[x],B=v[x+d];v[x]=A+B;v[x+d]=A-B;
 }
}
bool affine4(unsigned support){
 assert(support&1);
 unsigned span=1;
 for(unsigned x=1;x<16;x++)if((support>>x&1)&&!(span>>x&1)){
   unsigned add=0;for(unsigned y=0;y<16;y++)if(span>>y&1)add|=1u<<(x^y);
   span|=add;
 }
 return span==65535;
}
int main(){
 std::set<unsigned> inside,outside;
 for(unsigned f=0;f<65536;f++){
  std::array<int,16> v{};for(int x=0;x<16;x++)v[x]=1-2*(f>>x&1);H(v);
  unsigned T=0;for(int x=0;x<16;x++)if(v[x]%3)T|=1u<<x;
  if(std::popcount(T)>7)continue;
  (T&1?inside:outside).insert(T);
 }
 std::printf("support banks %zu/%zu\n",inside.size(),outside.size());
 assert(inside.size()==141 && outside.size()==255);
 for(int special:{5,7}){
   int regular=19-special;long long count=0,pass=0;
   const int cost[5]={0,8,4,6,2};
   const auto& last=(special==5)?outside:inside;
   for(unsigned a:{1u,15u,127u})for(unsigned b:inside)for(unsigned c:inside)if(b<=c)for(unsigned d:last){
     unsigned T=a|b|c|d;
     if(std::popcount(T)>(regular/2+1)||std::popcount(T)<5||!affine4(T))continue;
     int used=0;
     for(int x=1;x<16;x++)used+=cost[(a>>x&1)+(b>>x&1)+(c>>x&1)+(d>>x&1)];
     ++count;
     if(used<=regular){++pass;if(pass<=4)std::printf("survive %d: %u %u %u %u cost %d\n",special,a,b,c,d,used);}
   }
   std::printf("special=%d rank-four candidates %lld relaxed survivors %lld\n",special,count,pass);
   assert(pass==0 && count==(special==5?43164:2152));
 }
}
