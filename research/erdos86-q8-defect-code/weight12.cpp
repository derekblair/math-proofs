#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <utility>
using U=std::uint64_t;using P=std::pair<U,U>;
std::array<U,64>T;std::array<U,13> nsmall{};
std::set<P> observed,expected8,expected12;
inline int w(U x){return __builtin_popcountll(x);}
U mul(U x){U y=0;while(x){int j=__builtin_ctzll(x);y^=T[j];x&=x-1;}return y;}
void go(int start,int rem,int k,U x,U y){
 if(!rem){int z=k+w(y);if(z<=12){++nsmall[z];observed.insert({x,y});observed.insert({y,x});}return;}
 for(int j=start;j<=64-rem;++j)go(j+1,rem-1,k,x|(U(1)<<j),y^T[j]);
}
int main(){
 for(int j=0;j<64;++j){U a=U(1)<<j;for(int t=0;t<6;++t)a|=U(1)<<(j^(1<<t));T[j]=a;}
 for(int j=0;j<64;++j)assert(mul(T[j])==(U(1)<<j));
 std::array<P,128>M;
 for(int j=0;j<64;++j){M[j]={T[j],U(1)<<j};M[j+64]={U(1)<<j,T[j]};}
 for(int i=0;i<128;++i){assert(w(M[i].first)+w(M[i].second)==8);expected8.insert(M[i]);for(int j=0;j<i;++j)if(__builtin_popcount(i^j)<=2){
  P v{M[i].first^M[j].first,M[i].second^M[j].second};assert(w(v.first)+w(v.second)==12);expected12.insert(v);
 }}
 for(int k=0;k<=6;++k)go(0,k,k,0,0);
 std::set<P> exp=expected8;exp.insert(expected12.begin(),expected12.end());exp.insert({0,0});
 assert(expected8.size()==128&&expected12.size()==1792&&observed==exp);
 assert(nsmall[0]==1&&nsmall[8]==64&&nsmall[12]==1120);
 for(int d=1;d<12;++d)if(d!=8)assert(nsmall[d]==0);
 // Lift-character and quadratic cut identities on a spanning set.
 for(int j=0;j<128;++j){
  const P v=M[j];
  for(int a=0;a<7;++a){
   int u=0;for(int x=0;x<128;++x)if((x>>a)&1)u^=((x<64?v.first:v.second)>>(x&63))&1;
   assert(u==1);
   for(int b=a+1;b<7;++b){int q=0;for(int x=0;x<128;++x)if((x>>a&1)&&(x>>b&1))q^=((x<64?v.first:v.second)>>(x&63))&1;
    assert(q==((j>>a^j>>b)&1));
   }
  }
 }
 std::cout<<"first-half<=6: weights 0/8/12 "<<nsmall[0]<<"/"<<nsmall[8]<<"/"<<nsmall[12]
          <<"; full distinct "<<observed.size()<<"; columns "<<expected8.size()
          <<"; near-pair sums "<<expected12.size()<<"; spanning-set identities passed\n";
}
