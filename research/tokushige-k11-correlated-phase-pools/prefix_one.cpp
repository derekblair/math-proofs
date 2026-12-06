#include <array>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <limits>
#include <vector>
std::array<std::array<int,10>,10> lo{};
std::array<std::array<int,10>,10> count{};
int main(){
 for(auto &a:lo)a.fill(std::numeric_limits<int>::max());
 for(int i=0;i<19683;++i){
  int id=i;
  std::vector<std::pair<int,int>> terms;
  int r1=0,r2=0;
  for(int j=0;j<9;++j){
   int r=id%3;id/=3;
   if(r){terms.emplace_back(j,r);if(r==1)r1++;else r2++;}
  }
  if((r1+2*r2)%3!=1)continue;
  const int n=r1+2*r2,h=(n-1)/3;
  std::array<int,9> ct{};
  auto solve=[&](auto &&self,int j)->int{
   if(j==(int)terms.size()){
    for(int i=0;i<9;i++)if(ct[i]<h-i/3 || ct[i]>h+i/3)return 0;
    return 1;
   }
   const auto [i,r]=terms[j];int c[]={0,i/3,i%3};int val=0;
   for(int phase=0;phase<3;++phase){
    bool ok=true;
    for(int row=0;row<3;row++)for(int t=0;t<r;t++){
      int p=3*row+(phase+t+3-c[row])%3;
      if(++ct[p]>h+row)ok=false;
    }
    if(ok)val+=self(self,j+1);
    for(int row=0;row<3;row++)for(int t=0;t<r;t++)--ct[3*row+(phase+t+3-c[row])%3];
   }
   return val;
  };
  int z=0;
  for(int j=0;j<(int)terms.size();j++)if(terms[j].second==1){
    auto del=terms[j];terms.erase(terms.begin()+j);
    z+=solve(solve,0)>0;
    terms.insert(terms.begin()+j,del);
  }
  lo[r1][r2]=std::min(lo[r1][r2],z);++count[r1][r2];
 }
 int m=0;for(int r1=0;r1<=9;++r1)for(int r2=0;r2<=9;++r2)if(count[r1][r2]){
   m+=count[r1][r2];std::cout<<r1<<' '<<r2<<' '<<lo[r1][r2]<<' '<<count[r1][r2]<<'\n';
 }
 assert(m==6561);
}
