#include "fixed_roots.hpp"
#include <iostream>
#include <vector>
int main(){
 unsigned long count=0;
 for(unsigned p=2;p<=500;p++){
  bool prime=true;
  for(unsigned d=2;d*d<=p;d++)if(p%d==0){prime=false;break;}
  if(!prime)continue;
  FixedRoots::Prime M(p);
  for(unsigned e:{3,4,5}){
   std::vector<std::vector<int>> ex(p);
   for(unsigned y=1;y<p;y++)ex[FixedRoots::pw(y,e,p)].push_back(y);
   for(unsigned y=1;y<p;y++){
    auto r=M.roots(e,y);
    std::sort(r.r.begin(),r.r.begin()+r.cnt);
    assert(std::vector<int>(r.r.begin(),r.r.begin()+r.cnt)==ex[y]);
    ++count;
   }
  }
 }
 std::cout<<count<<" complete residue/root controls\n";
}
