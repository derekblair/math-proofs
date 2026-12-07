#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using Row=std::array<unsigned,4>;
using Map=std::array<unsigned,64>;
using Key=uint32_t;
int main(int ac,char**av){
 assert(ac==5);int q=std::stoi(av[1]);assert(2<=q&&q<=4);
 std::ifstream base(av[2]),maps(av[3]),atlas(av[4]);assert(base&&maps&&atlas);
 std::string rep;assert(bool(base>>rep)&&rep=="rep");
 std::array<int,64> F{};unsigned zeros=0;
 for(int& f:F){assert(bool(base>>f));zeros+=!f;}
 zeros*=2;assert(zeros==46);
 std::vector<Map> G;Map g{};
 while(maps>>g[0]){
  for(int i=1;i<64;i++)assert(bool(maps>>g[i]));
  for(int i=0;i<64;i++)assert(g[i]<64&&F[i]==F[g[i]]);
  auto a=g;std::sort(a.begin(),a.end());for(unsigned i=0;i<64;i++)assert(a[i]==i);
  G.push_back(g);
 }
 assert(G.size()==144);
 std::unordered_set<Key> all;
 unsigned id,n=0;
 while(atlas>>id){
  assert(id==n++);
  Row in{};for(int j=0;j<q;j++){
   int x,s;assert(bool(atlas>>x>>s)&&0<=x&&x<128&&!F[x&63]&&(s==1||s==-1));
   in[j]=2*x+(s>0);
   if(j)assert((in[j-1]>>1)<unsigned(x));
  }
  int expect;assert(bool(atlas>>expect)&&expect>0);
  std::unordered_set<Key> orb;
  for(const auto& g:G)for(unsigned a=0;a<128;a++){
   Row t{};for(int j=0;j<q;j++){
    unsigned x=(in[j]>>1),z=g[x&63]|(x&64);
    z^=64*(std::popcount((z|64)&a)&1);
    t[j]=2*z+(in[j]&1);
   }
   std::sort(t.begin(),t.begin()+q);
   assert(!std::lexicographical_compare(t.begin(),t.begin()+q,in.begin(),in.begin()+q));
   Key k=0;for(int j=0;j<q;j++)k=(k<<8)|t[j];
   if(orb.insert(k).second)assert(all.insert(k).second);
  }
  assert(orb.size()==unsigned(expect));
 }
 unsigned total=1;for(int i=0;i<q;i++)total=2*total*(zeros-i)/(i+1);
 assert(all.size()==total);
 std::cout<<"independent full group expansion quota "<<q<<": "<<total<<" signed supports in "<<n<<" disjoint orbits\n";
}
