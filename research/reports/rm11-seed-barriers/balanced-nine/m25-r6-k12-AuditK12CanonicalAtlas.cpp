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
using U=__uint128_t;
using K=uint64_t;
using Map=std::array<unsigned,64>;
using List=std::array<unsigned,6>;
int main(int ac,char**av){
 assert(ac==5);int q=std::stoi(av[1]);assert(q==5||q==6);
 std::ifstream base(av[2]),maps(av[3]),atlas(av[4]);assert(base&&maps&&atlas);
 std::string rep;assert(bool(base>>rep)&&rep=="rep");
 std::array<int,64> F{};for(int& f:F)assert(bool(base>>f));
 std::vector<Map> G;Map g{};
 while(maps>>g[0]){
  for(int i=1;i<64;i++)assert(bool(maps>>g[i]));
  U seen=0;for(int i=0;i<64;i++){
   assert(g[i]<64&&F[g[i]]==F[i]&&!(seen>>g[i]&1));seen|=U(1)<<g[i];
   unsigned y=0;for(int j=0;j<6;j++)if(i>>j&1)y^=g[1<<j];
   assert(y==g[i]);
  }
  G.push_back(g);
 }
 assert(G.size()==144);
 std::array<U,64> flips{};
 for(unsigned x=0;x<64;x++)for(unsigned a=0;a<128;a++)
  if(std::popcount((x|64)&a)&1)flips[x]|=U(1)<<a;
 auto key=[](const List& a,int n){
  K k=0;for(int j=0;j<n;j++)k=(k<<10)|a[j];
  return k;
 };
 std::unordered_set<K> seen;
 int n=0,id,weight;
 while(atlas>>id){
  assert(id==n++);
  std::array<unsigned,64> D{};U used=0;
  for(int j=0;j<q;j++){
   unsigned x;int s;assert(bool(atlas>>x>>s)&&x<128&&!F[x&63]&&(s==1||s==-1)&&!(used>>x&1));
   used|=U(1)<<x;D[x&63]|=1u<<((x>>6)+2*(s==1));
  }
  assert(bool(atlas>>weight)&&weight==0);List a{};int m=0;
  for(unsigned x=0;x<64;x++)if(D[x])a.at(m++)=(x<<4)|D[x];
  K claimed=key(a,m);assert(seen.insert(claimed).second);
  for(const auto& g:G){
   List b{};for(int j=0;j<m;j++)b[j]=(g[a[j]>>4]<<4)|(a[j]&15);
   std::sort(b.begin(),b.begin()+m);
   U possible=~U(0);
   for(int j=0;j<m;j++){
    const unsigned x=b[j]>>4,v=b[j]&15,w=((v&5)<<1)|((v&10)>>1);
    if(v==w)continue;
    U prefer=(v<w)?~flips[x]:flips[x];
    if(possible&prefer){possible&=prefer;b[j]=(x<<4)|std::min(v,w);}
    else {possible&=~prefer;b[j]=(x<<4)|std::max(v,w);}
    assert(possible);
   }
   assert(key(b,m)>=claimed);
  }
 }
 assert(n==(q==5?22752:167727)); // Also checked by independent Burnside count.
 std::cout<<"independent 128-element shear-mask normalization quota "<<q<<": "<<n
          <<" distinct canonical representatives, matching Burnside\n";
}
