#include <algorithm>
#include <array>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
int main(){
for(int k=2;k<=9;k++){
 vector<int> l(k);iota(l.begin(),l.end(),3);
 vector<int> red{1};red.insert(red.end(),l.begin(),l.end());red.push_back(2);
 const int all=((1<<k)-1)<<3;long long n=0;int worst=0;
 array<int,16> r{};
 for(int i=0;i<=k;i++){r[red[i]]|=1<<red[i+1];r[red[i+1]]|=1<<red[i];}
 do for(int j=2;j<k-1;j++){
  vector<int>b{1};b.insert(b.end(),l.begin(),l.begin()+j);b.push_back(0);
  b.insert(b.end(),l.begin()+j,l.end());b.push_back(2);
  auto g=r;bool ok=true;
  for(int i=0;i<=k+1;i++){int u=b[i],v=b[i+1];if(r[u]>>v&1){ok=false;break;}g[u]|=1<<v;g[v]|=1<<u;}
  if(!ok)continue;++n;
  array<int,16> best{};best.fill(k+2);
  auto go=[&](auto&&self,int x,int rem,int m,int dif)->void{
   if(!rem){
    if(g[x]>>2&1){dif+=!(r[x]>>2&1);if(dif)for(int z=m;z;z&=z-1){int ii=__builtin_ctz(z);best[ii]=min(best[ii],dif);}}
    return;
   }
   for(int v=rem&g[x];v;v&=v-1){int y=__builtin_ctz(v),rr=(r[x]>>y)&1;
    int mm=rr&&x>=3&&y>=3?1<<(min(x,y)-2):0; self(self,y,rem^(1<<y),m|mm,dif+!rr);
   }
  };go(go,1,all,0,0);
  for(int i=1;i<k;i++)if(best[i]>worst){worst=best[i];printf("record k=%d diff=%d m=%d,%d B=",k,worst,red[i],red[i+1]);for(int v:b)printf("%d,",v);puts("");}

 }while(next_permutation(l.begin(),l.end()));
 printf("k=%d decompositions=%lld max-dist=%d\n",k,n,worst);fflush(stdout);
}
}
