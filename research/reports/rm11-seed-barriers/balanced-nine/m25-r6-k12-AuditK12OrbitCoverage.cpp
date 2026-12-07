#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using U=__uint128_t;
using Sites=std::array<unsigned,12>;
struct Hash{
 size_t operator()(U x) const {
  uint64_t a=uint64_t(x),b=uint64_t(x>>64);
  a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;a^=a>>31;
  b^=b>>31;b*=0xbf58476d1ce4e5b9ULL;b^=b>>29;b*=0x94d049bb133111ebULL;b^=b>>30;
  return a^b;
 }
};
int main(int ac,char**av){
 assert(ac==5);std::array<int,64> F{},A{};std::string label;
 std::ifstream base(av[1]),maps(av[2]),reps(av[3]);assert(base&&maps&&reps);
 assert(bool(base>>label)&&label=="rep");
 for(int& x:F)assert(bool(base>>x));
 for(int& x:A)assert(bool(base>>x));
 std::vector<std::array<unsigned,64>> G;
 std::array<unsigned,64> g{};
 while(maps>>g[0]){
  for(int i=1;i<64;i++)assert(bool(maps>>g[i]));
  U seen=0;for(int i=0;i<64;i++){
   assert(g[i]<64&&F[i]==F[g[i]]&&!(seen>>g[i]&1));seen|=U(1)<<g[i];
   unsigned val=0;for(int j=0;j<6;j++)if(i>>j&1)val^=g[1<<j];
   assert(g[i]==val);
  }G.push_back(g);
 }
 assert(G.size()==144);
 auto parse=[&](const std::string& line,Sites& x){
  std::istringstream s(line);std::string tag;int k,z,h;assert(bool(s>>tag>>k>>z>>h));
  if(tag!="pin")return U(0);
  assert(k==12&&1<=z&&z<128&&(h==0||h==1));U t=0;
  for(unsigned&i:x){
   char colon;int sign;assert(bool(s>>i>>colon>>sign)&&colon==':'&&i<128);
   assert(F[i&63]==sign&&(sign==1||sign==-1)&&!(t>>i&1));t|=U(1)<<i;
  }
  assert(!(s>>tag));return t;
 };
 std::unordered_map<U,unsigned,Hash> raw;std::string line;Sites X{};
 unsigned nRaw=0,nRep=0,nMatched=0;
 while(std::getline(std::cin,line))if(U k=parse(line,X)){
  assert(raw.emplace(k,0).second);++nRaw;
 }
 assert(nRaw==unsigned(std::stoul(av[4])));
 while(std::getline(reps,line))if(U k=parse(line,X)){
  assert(raw.contains(k));++nRep;
  for(auto& g:G){
   Sites Y{};for(unsigned i=0;i<X.size();i++)Y[i]=g[X[i]&63]|(X[i]&64);
   for(unsigned a=0;a<128;a++){
    // All layer shears: x6 -> x6 + a_0..5.x + a_6.
    U t=0;
    for(auto y:Y)t|=U(1)<<(y^(64*(std::popcount((y|64)&a)&1)));
    auto it=raw.find(t);
    if(it==raw.end())continue;
    if(!it->second){it->second=nRep;++nMatched;}
    else assert(it->second==nRep); // Also detects representative overlap.
   }
  }
 }
 assert(nMatched==nRaw);
 std::cout<<"independent exhaustive orbit re-expansion "<<nMatched<<" of "<<nRaw<<" raw supports from "<<nRep<<" distinct representatives\n";
}
