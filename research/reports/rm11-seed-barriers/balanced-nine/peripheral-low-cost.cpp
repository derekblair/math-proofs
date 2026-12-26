#include <array>
#include <cassert>
#include <bit>
#include <cstdio>
#include <vector>
int chi(int x,int y){return 1-2*(std::popcount(unsigned(x&y))&1);}
int main(){
 for(int cost=0;cost<=3;cost++){
  std::array<unsigned,33> H{};
  for(int a=0;a<4;a++){
   int missing=2-std::popcount(unsigned(a)),ex=cost-2*missing;
   if(ex<0)continue;
   std::vector<int> sites;
   if(a&1)sites.push_back(0);
   if(a&2)sites.push_back(31);
   auto go=[&](auto&& self,int i,int left)->void{
    if(!left){
     for(unsigned n=0;n<(1u<<sites.size());n++){
      int cnt=0;
      for(int y=0;y<32;y++){
       int w=0;
       for(size_t k=0;k<sites.size();k++)w+=chi(y,sites[k])*(1-2*int((n>>k)&1));
       cnt+=w%3!=0;
      }
      H[cnt]++;
     }
     return;
    }
    for(;i<=31-left;i++){sites.push_back(i);self(self,i+1,left-1);sites.pop_back();}
   };
   go(go,1,ex);
  }
  printf("%d",cost);for(int k=0;k<=32;k++)if(H[k])printf(" %d:%u",k,H[k]);puts("");
 }
}
