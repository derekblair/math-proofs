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
 const int all=((1<<k)-1)<<3;long long n=0, unique=0, leak=0;
 array<int,16> r{};
 for(int i=0;i<=k;i++){r[red[i]]|=1<<red[i+1];r[red[i+1]]|=1<<red[i];}
 do for(int j=1;j<k;j++){
  vector<int>b{1};b.insert(b.end(),l.begin(),l.begin()+j);b.push_back(0);
  b.insert(b.end(),l.begin()+j,l.end());b.push_back(2);
  auto g=r;bool ok=true;
  for(int i=0;i<=k+1;i++){int u=b[i],v=b[i+1];if(r[u]>>v&1){ok=false;break;}g[u]|=1<<v;g[v]|=1<<u;}
  if(!ok)continue;++n;
  array<int,16> counts[3]{}, dec[3]{};
  for(int type=0;type<3;type++){
   const int st=type==0?1:0, end=type==2?1:2;
   array<array<int,16>,16> bit{};
   for(int i=1;i<k;i++)bit[red[i]][red[i+1]]=bit[red[i+1]][red[i]]=1<<i;
   auto left=g;auto go=[&](auto&&self,int x,int rem,int m)->void{
    if(!rem){if(g[x]>>end&1){
 left[x]^=1<<end;left[end]^=1<<x;int v=st,p=-1,nv=0;
 while(v!=end && nv<=k+3){int z=left[v] & ~(p<0?0:1<<p);if(!z)break;p=v;v=__builtin_ctz(z);nv++;}
 for(int z=m;z;z&=z-1){++counts[type][__builtin_ctz(z)];if(v==end&&nv==k+2)++dec[type][__builtin_ctz(z)];}
 left[x]^=1<<end;left[end]^=1<<x;}return;}
    for(int v=rem&g[x];v;v&=v-1){int y=__builtin_ctz(v);left[x]^=1<<y;left[y]^=1<<x;self(self,y,rem^(1<<y),m|bit[x][y]);left[x]^=1<<y;left[y]^=1<<x;}
   };go(go,st,all,0);
  }
  for(int i=1;i<k;i++)if(counts[0][i]==1){
   unique++;if(counts[2][i])leak++;
   if(!(dec[1][i]&1)){
    printf("FAIL k=%d mk=%d,%d rr=%d sw=%d leak=%d\n",k,red[i],red[i+1],counts[0][i],counts[1][i],counts[2][i]);printf("dec=%d,%d,%d\n",dec[0][i],dec[1][i],dec[2][i]);
    for(int v:b)printf("%d,",v);puts("");return 0;
   }
  }
 }while(next_permutation(l.begin(),l.end()));
 printf("k=%d decompositions=%lld fixed-singletons=%lld with-leak=%lld\n",k,n,unique,leak);fflush(stdout);
}
}
