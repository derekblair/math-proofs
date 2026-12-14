#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <utility>
using U=std::uint64_t;using P=std::pair<U,U>;
std::array<U,64>T;std::array<U,17> n{};
std::set<P> observed,expected;
inline int w(U x){return __builtin_popcountll(x);}
void go(int start,int rem,int k,U x,U y){
 if(!rem){int z=k+w(y);if(z<=16){++n[z];if(z==16){observed.insert({x,y});observed.insert({y,x});}}return;}
 for(int j=start;j<=64-rem;++j)go(j+1,rem-1,k,x|(U(1)<<j),y^T[j]);
}
int main(){
 for(int j=0;j<64;++j){U a=U(1)<<j;for(int t=0;t<6;++t)a|=U(1)<<(j^(1<<t));T[j]=a;}
 std::array<P,128>M;
 for(int j=0;j<64;++j){M[j]={T[j],U(1)<<j};M[j+64]={U(1)<<j,T[j]};}
 for(int i=0;i<128;++i)for(int j=0;j<i;++j)for(int k=0;k<j;++k){
  P a{M[i].first^M[j].first^M[k].first,M[i].second^M[j].second^M[k].second};
  if(w(a.first)+w(a.second)==16)expected.insert(a);
 }
 for(int k=1;k<=7;k+=2)go(0,k,k,0,0);
 assert(observed==expected);assert(observed.size()==34048);assert(n[8]==128&&n[16]==17024); for(int i=0;i<16;++i)if(i!=8)assert(n[i]==0);
 int extra=0;for(auto q:observed)if(!expected.count(q))extra++;
 std::cout<<"observed "<<observed.size()<<" expected triples "<<expected.size()<<" extra "<<extra<<"; first-half-scan";
 for(int i=0;i<=16;i++)if(n[i])std::cout<<" "<<i<<":"<<n[i];std::cout<<"\n";
}
