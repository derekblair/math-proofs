#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using K=uint32_t;
using Map=std::array<unsigned,128>;
int main(int ac,char**av){
 assert(ac==4);int q=std::stoi(av[1]);assert(0<=q&&q<=4);
 std::ifstream base(av[2]),gen(av[3]);assert(base&&gen);
 std::string s;assert(bool(base>>s)&&s=="rep");
 std::array<int,64> F{};for(int& f:F)assert(bool(base>>f));
 std::vector<Map> maps;Map g{};
 while(gen>>g[0]){
  for(int i=1;i<64;i++)assert(bool(gen>>g[i]));
  uint64_t seen=0;for(int x=0;x<64;x++){
   assert(g[x]<64&&F[x]==F[g[x]]&&!(seen>>g[x]&1));
   seen|=1ULL<<g[x];unsigned p=0;
   for(int b=0;b<6;b++)if(x>>b&1)p^=g[1<<b];
   assert(g[x]==p);g[x|64]=g[x]|64;
  }maps.push_back(g);
 }
 assert(!maps.empty());
 for(unsigned b=1;b<=64;b*=2){
  for(unsigned x=0;x<128;x++)g[x]=x^(64*bool((x|64)&b));
  maps.push_back(g);
 }
 std::vector<unsigned> Z;for(unsigned x=0;x<128;x++)if(!F[x&63])Z.push_back(x);
 assert(Z.size()==46);
 auto unpack=[&](K k){std::array<unsigned,4> a{};for(int i=q-1;i>=0;i--){a[i]=k&255;k>>=8;}return a;};
 auto pack=[&](const auto& a){K k=0;for(int i=0;i<q;i++)k=(k<<8)|a[i];return k;};
 std::unordered_set<K> seen;
 unsigned long long raw=0;unsigned id=0;
 auto visit=[&](K k){
  ++raw;if(!seen.insert(k).second)return;
  std::vector<K> orbit{k};
  for(size_t i=0;i<orbit.size();i++){
   auto a=unpack(orbit[i]);
   for(const auto& g:maps){
    std::array<unsigned,4> b{};
    for(int j=0;j<q;j++)b[j]=2*g[a[j]>>1]+(a[j]&1);
    std::sort(b.begin(),b.begin()+q);
    K f=pack(b);assert(f>=k);
    if(seen.insert(f).second)orbit.push_back(f);
   }
  }
  std::cout<<id++;
  auto a=unpack(k);for(int j=0;j<q;j++)std::cout<<' '<<(a[j]>>1)<<' '<<((a[j]&1)?1:-1);
  std::cout<<' '<<orbit.size()<<'\n';
 };
 auto rec=[&](auto&& self,int i,int left,K k)->void{
  if(!left){visit(k);return;}
  for(;i+left<=int(Z.size());i++){
   self(self,i+1,left-1,(k<<8)|(2*Z[i]));
   self(self,i+1,left-1,(k<<8)|(2*Z[i]+1));
  }
 };
 rec(rec,0,q,0);
 assert(raw==seen.size());
 std::cerr<<"quota "<<q<<" labelled "<<raw<<" signed orbits "<<id<<" generators "<<maps.size()<<'\n';
}
