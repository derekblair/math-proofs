#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <utility>
#include <vector>
using U=uint32_t;
using Row=std::pair<U,U>; // support and negative-site mask
static constexpr U basis=0x10117;  // {0,1,2,4,8,16}
static std::array<U,32> chars(){
 std::array<U,32> c{};
 for(int y=0;y<32;y++) for(int x=0;x<32;x++) if(std::popcount(unsigned(x&y))&1) c[y]|=U(1)<<x;
 return c;
}
static int u(Row p,const std::array<U,32>&c){
 int out=0;
 for(U t:c)out+=(10-2*std::popcount((p.second^t)&p.first))%3!=0;
 return out;
}
static std::set<Row> normalized_orbit(Row p){
 std::set<Row> out;
 std::vector<int> s;
 for(int x=0;x<32;x++)if((p.first>>x)&1)s.push_back(x);
 for(int t:s){
  std::array<int,32> v{};
  auto walk=[&](auto&& self,int h,U span,U gauge)->void{
   if(h==32){
    U tSup=0,tNeg=0;
    for(int x=0;x<32;x++){
     int z=v[x]^t;
     if((p.first>>z)&1){
      tSup|=U(1)<<x;
      if(((p.second>>z)^((p.second>>t)&1)^std::popcount(gauge&U(x)))&1)
       tNeg|=U(1)<<x;
     }
    }
    assert((tSup&basis)==basis && !(tNeg&basis));
    out.emplace(tSup,tNeg);return;
   }
   for(int x:s){
    int w=x^t;
    if((span>>w)&1)continue;
    U ext=span;
    for(int j=0;j<h;j++){v[h+j]=v[j]^w;ext|=U(1)<<v[h+j];}
    self(self,2*h,ext,gauge|((((p.second>>x)^(p.second>>t))&1)?h:0));
   }
  };
  walk(walk,1,1,0);
 }
 return out;
}
int main(){
 auto c=chars();std::map<Row,int> rows;
 // Direct signed character counts; no shared radix-2 Walsh implementation.
 unsigned visited=0;
 for(int a=0;a<32;a++)if(!((basis>>a)&1))
  for(int b=a+1;b<32;b++)if(!((basis>>b)&1))
   for(int d=b+1;d<32;d++)if(!((basis>>d)&1))
    for(int e=d+1;e<32;e++)if(!((basis>>e)&1))
     for(unsigned n=0;n<16;n++){
      Row p={basis|(U(1)<<a)|(U(1)<<b)|(U(1)<<d)|(U(1)<<e),
        ((n&1)?U(1)<<a:0)|((n&2)?U(1)<<b:0)|((n&4)?U(1)<<d:0)|((n&8)?U(1)<<e:0)};
      int k=u(p,c);visited++;
      if(k==11||k==14)assert(rows.emplace(p,k).second);
     }
 assert(visited==239200 && rows.size()==3070);
 const auto initial=rows;
 std::map<int,int> counts;
 std::map<int,int> sizes;
 while(!rows.empty()){
  auto [p,k]=*rows.begin();
  auto orb=normalized_orbit(p);
  assert(orb.contains(p));
  for(Row q:orb){assert(initial.at(q)==k);assert(rows.erase(q)==1);}
  printf("u=%d support=%08x neg=%08x normalizations=%zu\n",k,p.first,p.second,orb.size());
  counts[k]++;sizes[k]+=orb.size();
 }
 assert(sizes[11]==95 && sizes[14]==2975);
 assert(counts[11]==2 && counts[14]==4);
 printf("orbits u11=%d u14=%d\n",counts[11],counts[14]);
}
