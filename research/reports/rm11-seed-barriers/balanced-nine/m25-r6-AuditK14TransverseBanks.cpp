#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using U=uint64_t;
using V=std::array<int,64>;
using M=std::array<unsigned,64>;
int C(int x,int y){return 1-2*(std::popcount(unsigned(x&y))&1);}
int S(int n){switch(n){case 6:case -2:case -10:case -18:return 1;case -6:case 2:case 10:case 18:return -1;default:return 0;}}
int main(int ac,char**av){
 assert(ac==4);
 std::ifstream base(av[1]),group(av[2]);std::string rep;assert(bool(base>>rep)&&rep=="rep");
 V F{},A{};for(int& v:F)assert(bool(base>>v));for(int& v:A)assert(bool(base>>v));
 std::array<V,64>sy{};for(int x=0;x<64;x++)for(int y=0;y<64;y++)sy[x][y]=C(x,y);
 std::vector<M>G;M g{};
 while(group>>g[0]){
  for(int i=1;i<64;i++)assert(bool(group>>g[i]));
  M t=g;std::sort(t.begin(),t.end());
  for(unsigned i=0;i<64;i++)assert(t[i]==i&&F[i]==F[g[i]]);
  G.push_back(g);
 }
 assert(G.size()==144);
 for(int p:{3,5,7,9,11}){
  std::string root=std::string(av[3])+"/p"+std::to_string(p);
  std::ifstream flag(root+".active");int flips;assert(bool(flag>>flips)&&(flips==0||flips==1));
  std::ifstream raw(root+(p==7&&flips==0?"-other":"")+".bank.tsv"),orbits(root+".orbit.tsv");
  assert(raw&&orbits);
  int fixed=flips?p:14-p,other=14-fixed;
  auto get=[&](std::istream& in,V& a){
   if(!(in>>a[0]))return false;
   for(int i=1;i<64;i++)assert(bool(in>>a[i]));
   return true;
  };
  auto parse=[&](const V& a){
   U support=0;
   for(int x=0;x<64;x++){
    int s=0;for(int y=0;y<64;y++)s+=a[y]*sy[x][y];
    if(!s)continue;
    assert(F[x]&&s==64*F[x]); support|=U(1)<<x;
   }
   assert(std::popcount(support)==fixed);
   for(int y=0;y<64;y++){
    bool ok=false;
    for(int b=-other;b<=other;b+=2){
     int c=flips?a[y]:b,d=flips?b:a[y];
     int s=S(A[y]-3*(c+d));if(s&&S(-3*(c-d))==s){ok=true;break;}
    }
    assert(ok);
   }
   return support;
  };
  std::unordered_map<U,int> pool;V a{};
  while(get(raw,a))assert(pool.emplace(parse(a),0).second);
  int n=0,filled=0;
  while(get(orbits,a)){
   U head=parse(a);assert(pool.contains(head));n++;
   for(const auto& g:G){
    U r=0;
    for(U xs=head;xs;xs&=xs-1)r|=U(1)<<g[std::countr_zero(xs)];
    auto it=pool.find(r);assert(it!=pool.end());
    if(!it->second){it->second=n;filled++;}
    else assert(it->second==n);
   }
  }
  assert(filled==int(pool.size()));
  printf("p=%d fixed-active=%d raw=%zu exact orbit cover=%d reps=%d\n",p,flips,pool.size(),filled,n);
 }
}
