#include <array>
#include <bit>
#include <iostream>
#include <utility>
using namespace std;
int main(){
 array<pair<unsigned,unsigned>,28> ei{};unsigned o=0;
 for (unsigned i=0;i<8;i++)for (unsigned j=i+1;j<8;j++)ei[o++]={i,j};
 array<unsigned,8>a{};array<int,29> best{};int m=0,w=0,t=0;unsigned last=0;
 for(unsigned i=1;i<(1u<<28);++i){
  unsigned next=i^(i>>1),p=countr_zero(next^last);
  auto [u,v]=ei[p]; const bool add=(next>>p)&1u;
  int common=popcount(a[u]&a[v]);
  if(add){w+=popcount(a[u])+popcount(a[v]);t+=common;++m;}
  else{w-=popcount(a[u])+popcount(a[v])-2;t-=common;--m;}
  a[u]^=1u<<v;a[v]^=1u<<u;last=next;
  best[m]=max(best[m],w-3*t);
 }
 for(auto b:best)cout<<b<<' ';cout<<'\n';
}
