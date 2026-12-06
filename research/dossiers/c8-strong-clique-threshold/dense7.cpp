#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int bc(unsigned x){return __builtin_popcount(x);}
int main(){
 int B[7][7]{},p=0;for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)B[i][j]=B[j][i]=1<<p++;
 array<int,7> P{};iota(P.begin(),P.end(),0);
 vector<pair<unsigned,unsigned>> paths;
 do{
  if(P.front()>=P.back())continue;
  unsigned K=0;for(int j=0;j<6;j++)K|=B[P[j]][P[j+1]];
  paths.push_back({K,B[P.front()][P.back()]});
 }while(next_permutation(P.begin(),P.end()));
 array<long,22> total{},bad{},maxN{};
 for(unsigned F=0;F<(1<<21);F++){
  int t=21-bc(F);if(t<17)continue;
  unsigned H=(1u<<21)-1-F, ends=0;
  for(auto [K,d]:paths)if(!(K&F))ends|=d;
  vector<unsigned>A;
  array<unsigned,128> R{};
  for(unsigned mask=0;mask<128;mask++){
   unsigned Q=0;for(int i=0;i<7;i++)if(mask>>i&1)for(int j=i+1;j<7;j++)if(mask>>j&1)Q|=B[i][j];
   R[mask]=Q;
   if(!(Q&ends)){A.push_back(mask);maxN[t]=max(maxN[t],long(bc(mask)));}
  }
  bool good=false;
  for(auto a:A)for(auto b:A)if(!(R[127^(a|b)]&H)){good=true;break;}
  total[t]++;if(good)bad[t]++;
 }
 for(int t=17;t<=21;t++){assert(total[t]>0 && maxN[t]<=2 && bad[t]==0);cout<<t<<' '<<total[t]<<' '<<maxN[t]<<' '<<bad[t]<<'\n';}
 assert(accumulate(total.begin(),total.end(),0L)==7547);
}
