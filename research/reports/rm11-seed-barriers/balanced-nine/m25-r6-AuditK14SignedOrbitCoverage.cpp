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
using U=uint64_t;
using Key=std::array<U,4>;
using Sites=std::array<std::pair<unsigned,int>,14>;
struct Hash{
 static U mix(U a) {
  a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);
 }
 size_t operator()(const Key& a)const{
  return mix(a[0])^std::rotl(mix(a[1]),13)^std::rotl(mix(a[2]),26)^std::rotl(mix(a[3]),47);
 }
};
int main(int ac,char**av){
 assert(ac==6);std::array<int,64> F{},A{};std::string label;int q=std::stoi(av[5]);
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
 std::array<U,128> shears;
 for(unsigned a=0;a<128;a++){
  U m=0;for(unsigned x=0;x<64;x++)if(std::popcount((x|64)&a)&1)m|=U(1)<<x;shears[a]=m;
 }
 auto parse=[&](const std::string& line,Sites& sites,Key& t){
  std::istringstream s(line);std::string tag;int k,z,h;assert(bool(s>>tag));
  if(tag!="pin"){assert(tag=="terminal");return false;}
  assert(bool(s>>k>>z>>h));
  assert(k==14&&1<=z&&z<128&&(h==0||h==1));t={};int off=0;
  for(auto&[i,sign]:sites){
   char colon;assert(bool(s>>i>>colon>>sign)&&colon==':'&&i<128&&(sign==1||sign==-1));
   unsigned layer=i>>6,signbit=sign<0;
   U b=U(1)<<(i&63);
   assert((F[i&63]==0||F[i&63]==sign)&&!((t[layer]|t[layer+2])&b));
   t[layer+2*signbit]|=b;off+=!F[i&63];
  }
  assert(!(s>>tag)&&off==q);return true;
 };
 std::unordered_map<Key,unsigned,Hash> raw;
 std::string line;Sites X{};Key k{};
 unsigned nRaw=0,nRep=0,nMatched=0;
 unsigned expected=std::stoul(av[4]);raw.reserve(expected);
 while(std::getline(std::cin,line))if(parse(line,X,k)){
  assert(raw.emplace(k,0).second);++nRaw;
 }
 assert(nRaw==expected);
 while(std::getline(reps,line))if(parse(line,X,k)){
  assert(raw.contains(k));++nRep;
  for(const auto& g:G){
   Key t{};for(auto [x,s]:X)t[(x>>6)+2*(s<0)]|=U(1)<<g[x&63];
   for(U m:shears){
    U p=(t[0]^t[1])&m,n=(t[2]^t[3])&m;
    Key moved{t[0]^p,t[1]^p,t[2]^n,t[3]^n};
    auto it=raw.find(moved);
    if(it==raw.end())continue;
    if(!it->second){it->second=nRep;++nMatched;}
    else assert(it->second==nRep);
   }
  }
 }
 assert(nMatched==nRaw);
 std::cout<<"independent exhaustive signed orbit re-expansion "<<nMatched<<" of "<<nRaw<<" raw supports from "<<nRep<<" distinct representatives\n";
}
