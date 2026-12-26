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
#include <unordered_set>
#include <vector>
using U=uint64_t;
using Key=std::array<U,4>;
#ifndef PIN_SIZE
#define PIN_SIZE 16
#endif
using Sites=std::array<std::pair<unsigned,int>,PIN_SIZE>;
// Each shear swaps the layers independently at selected quotient sites.
// Both per-sign layer union and intersection are invariant under those swaps.
Key quotient(const Key& a) { return {a[0]|a[1],a[0]&a[1],a[2]|a[3],a[2]&a[3]}; }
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
 auto parse=[&](const std::string& line,Sites& sites,Key& t){
  std::istringstream s(line);std::string tag;int k,z,h;assert(bool(s>>tag));
  if(tag!="pin"){assert(tag=="terminal");return false;}
  assert(bool(s>>k>>z>>h));
  assert(k==PIN_SIZE&&1<=z&&z<128&&(h==0||h==1));t={};int off=0;
  for(auto&[i,sign]:sites){
   char colon;assert(bool(s>>i>>colon>>sign)&&colon==':'&&i<128&&(sign==1||sign==-1));
   unsigned layer=i>>6,signbit=sign<0;
   U b=U(1)<<(i&63);
   assert((F[i&63]==0||F[i&63]==sign)&&!((t[layer]|t[layer+2])&b));
   t[layer+2*signbit]|=b;off+=!F[i&63];
  }
  assert(!(s>>tag)&&off==q);return true;
 };
 struct Raw { Key layers; unsigned owner; };
 std::vector<Raw> raw;
 std::unordered_map<Key,std::vector<unsigned>,Hash> rawQ;
 std::string line;Sites X{};Key k{};
 unsigned nRaw=0,nRep=0,nMatched=0;
 unsigned expected=std::stoul(av[4]);raw.reserve(expected);rawQ.reserve(expected);
 while(std::getline(std::cin,line))if(parse(line,X,k)){
  auto& ids=rawQ[quotient(k)];
  for(unsigned j:ids)assert(raw[j].layers!=k);
  ids.push_back(nRaw++);raw.push_back({k,0});
 }
 assert(nRaw==expected);
 auto possible=[&](const Key& v,const Key& t){
  U p=t[0]^t[1],n=t[2]^t[3];
  U pd=v[0]^t[0],nd=v[2]^t[2];
  // Equal quotient keys guarantee the same variable sites per sign.
  assert((pd&~p)==0&&(nd&~n)==0);
  if((pd^nd)&p&n)return false;
  U want=pd|nd,support=p|n;
  if(!want)return true;
  std::array<unsigned,7> piv{};
  while(support){
   unsigned x=std::countr_zero(support);support&=support-1;
   unsigned row=(x|64U)|((want>>x&1U)<<7);
   while(row&127U){
    unsigned col=std::countr_zero(row);
    if(!piv[col]){piv[col]=row;row=0;break;}
    row^=piv[col];
   }
   if(row)return false;
  }
  return true;
 };
 U visited=0,skip=0,checks=0;
 while(std::getline(reps,line))if(parse(line,X,k)){
  auto root=rawQ.find(quotient(k));assert(root!=rawQ.end());
  assert(std::any_of(root->second.begin(),root->second.end(),
                     [&](unsigned j){return raw[j].layers==k;}));
  ++nRep;
  for(const auto& g:G){
   Key t{};for(auto [x,s]:X)t[(x>>6)+2*(s<0)]|=U(1)<<g[x&63];
   ++visited;auto it=rawQ.find(quotient(t));if(it==rawQ.end()){++skip;continue;}
   for(unsigned j:it->second){
    ++checks;auto& v=raw[j];if(!possible(v.layers,t))continue;
    if(!v.owner){v.owner=nRep;++nMatched;}
    else assert(v.owner==nRep);
   }
  }
 }
 assert(nMatched==nRaw);
 std::cerr<<"linear-map checks "<<visited<<"; quotient misses "<<skip<<"; raw quotient buckets "<<rawQ.size()<<"; exact shear systems "<<checks<<'\n';
 std::cout<<"independent exhaustive signed orbit re-expansion "<<nMatched<<" of "<<nRaw<<" raw supports from "<<nRep<<" distinct representatives\n";
}
