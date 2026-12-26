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
using U=uint64_t;
using Map=std::array<unsigned,64>;
using List=std::array<unsigned,6>;
int main(int ac,char**av){
 assert(ac==5);int q=std::stoi(av[1]);assert(q==5||q==6);
 std::ifstream base(av[2]),maps(av[3]),parent(av[4]);assert(base&&maps&&parent);
 std::string rep;assert(bool(base>>rep)&&rep=="rep");
 std::array<int,64> F{};for(int& f:F)assert(bool(base>>f));
 std::vector<Map> G;Map g{};
 while(maps>>g[0]){
  for(int i=1;i<64;i++)assert(bool(maps>>g[i]));
  U seen=0;for(unsigned i=0;i<64;i++){
   assert(g[i]<64&&F[g[i]]==F[i]&&!(seen>>g[i]&1));
   seen|=U(1)<<g[i];
  }
  G.push_back(g);
 }
 assert(G.size()==144);
 std::vector<unsigned>Z;for(unsigned x=0;x<128;x++)if(!F[x&63])Z.push_back(x);
 assert(Z.size()==46);
 auto normalize=[](List a,int n)->U{
  std::sort(a.begin(),a.begin()+n);
  std::array<unsigned,7> basis{},value{};
  U key=0;
  for(int i=0;i<n;i++){
   unsigned x=a[i]>>4,w=a[i]&15,swap=((w&5)<<1)|((w&10)>>1);
   if(w!=swap){
    unsigned v=x|64,f=0;
    while(v){
     unsigned j=std::countr_zero(v);
     if(basis[j]){v^=basis[j];f^=value[j];}
     else{basis[j]=v;value[j]=f^unsigned(swap<w);f=unsigned(swap<w);break;}
    }
    if(f)w=swap;
   }
   key=(key<<10)|(x<<4)|w;
  }
  return key;
 };
 std::unordered_set<U> shearCache, canonical;
 shearCache.reserve(q==6?2000000:250000);
 canonical.reserve(q==6?200000:28000);
 int i,nParent=0;unsigned long long tried=0;
 while(parent>>i){
  assert(i==nParent++);
  uint64_t low=0,high=0;
  std::array<unsigned,64> P{};
  for(int j=0;j<q-1;j++){
   unsigned x;int s;assert(bool(parent>>x>>s)&&x<128&&F[x&63]==0&&(s==1||s==-1));
   U& layer=x<64?low:high;U bit=U(1)<<(x&63);assert(!(layer&bit));layer|=bit;
   P[x&63]|=1u<<((x>>6)+2*(s>0));
  }
  int weight;assert(bool(parent>>weight)&&weight>=0);
  for(unsigned x:Z){
   if(((x<64?low:high)>>(x&63))&1)continue;
   for(unsigned sign=0;sign<2;sign++){
    tried++;
    P[x&63]|=1u<<((x>>6)+2*sign);
    List a{};int n=0;
    for(unsigned z=0;z<64;z++)if(P[z])a.at(n++)=(z<<4)|P[z];
    P[x&63]^=1u<<((x>>6)+2*sign);
    U best=normalize(a,n);
    if(!shearCache.insert(best).second)continue;
    for(const auto& g:G){
     List b{};for(int j=0;j<n;j++)b[j]=(g[a[j]>>4]<<4)|(a[j]&15);
     best=std::min(best,normalize(b,n));
    }
    canonical.insert(best);
   }
  }
 }
 assert(nParent==(q==5?3056:22752));
 assert(canonical.size()==unsigned(q==5?22752:167727));
 std::vector<U>A(canonical.begin(),canonical.end());std::sort(A.begin(),A.end());
 for(unsigned id=0;id<A.size();id++){
  U key=A[id];std::vector<std::pair<unsigned,int>> points;
  while(key){
   unsigned t=key&1023;key>>=10;
   for(unsigned b=0;b<4;b++)if(t>>b&1)points.emplace_back((t>>4)|(64*(b&1)),(b&2)?1:-1);
  }
  std::sort(points.begin(),points.end());assert(points.size()==unsigned(q));
  std::cout<<id;for(auto [x,s]:points)std::cout<<' '<<x<<' '<<s;std::cout<<" 0\n";
 }
 std::cerr<<"q "<<q<<" canonical parents "<<nParent<<" labelled extensions "<<tried
          <<" distinct shear normal forms "<<shearCache.size()<<" accepted full signed orbit representatives "<<A.size()<<'\n';
}
