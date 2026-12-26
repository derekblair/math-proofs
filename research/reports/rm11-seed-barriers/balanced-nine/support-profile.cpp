#include <array>
#include <algorithm>
#include <bit>
#include <cstdio>
#include <vector>
using namespace std;
int main(){
 for(int m: {5,6,10})for(int a=(m==10?5:3);a<=5 && a+1<=m;a++){
  array<int,33> counts{};
  vector<int>S{0},choices;
  for(int i=0;i<a;i++)S.push_back(1<<i);
  for(int x=0;x<(1<<a);x++)if(find(S.begin(),S.end(),x)==S.end())choices.push_back(x);
  auto next=[&](auto&&self,int j)->void{
   if(int(S.size())==m){
    for(int b=0;b<(1<<(m-a-1));b++){
     int W[32]{};
     for(int i=0;i<m;i++)W[S[i]]=i<=a||!(b>>(i-a-1)&1)?1:-1;
     for(int z=1;z<32;z*=2)for(int x=0;x<32;x++)if(!(x&z)){int p=W[x],q=W[x|z];W[x]=p+q;W[x|z]=p-q;}
     int nn=0;for(int x:W)nn+=(x%3!=0);
     counts[nn]++;
    }
    return;
   }
   for(;j<=int(choices.size())-(m-int(S.size()));j++){
    S.push_back(choices[j]);self(self,j+1);S.pop_back();
   }
  };
  next(next,0);
  printf("m%d r%d:",m,a);for(int i=0;i<=32;i++)if(counts[i])printf(" %d:%d",i,counts[i]);puts("");
 }
}
