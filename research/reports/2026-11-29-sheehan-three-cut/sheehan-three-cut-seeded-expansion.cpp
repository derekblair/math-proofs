#include <algorithm>
#include <array>
#include <cstdio>
#include <numeric>
#include <vector>
#include <set>
using namespace std;
int main(){
for(int k=2;k<=8;k++){
 vector<int> l(k);iota(l.begin(),l.end(),3);
 vector<int> red{1};red.insert(red.end(),l.begin(),l.end());red.push_back(2);
 const int all=((1<<k)-1)<<3;long long n=0, unique=0, leak=0; int mx=0, passes=0;
 array<int,16> r{};
 for(int i=0;i<=k;i++){r[red[i]]|=1<<red[i+1];r[red[i+1]]|=1<<red[i];}
 do for(int j=1;j<k;j++){
  vector<int>b{1};b.insert(b.end(),l.begin(),l.begin()+j);b.push_back(0);
  b.insert(b.end(),l.begin()+j,l.end());b.push_back(2);
  auto g=r;bool ok=true;
  for(int i=0;i<=k+1;i++){int u=b[i],v=b[i+1];if(r[u]>>v&1){ok=false;break;}g[u]|=1<<v;g[v]|=1<<u;}
  if(!ok)continue;++n;
  array<int,16> counts[3]{};
  for(int type=0;type<3;type++){ if(type>0){ bool one=false; for(int i=1;i<k;i++)one|=counts[0][i]==1; if(!one)break; }
   const int st=type==0?1:0, end=type==2?1:2;
   array<array<int,16>,16> bit{};
   for(int i=1;i<k;i++)bit[red[i]][red[i+1]]=bit[red[i+1]][red[i]]=1<<i;
   auto go=[&](auto&&self,int x,int rem,int m)->void{
    if(!rem){if(g[x]>>end&1)for(int z=m;z;z&=z-1)++counts[type][__builtin_ctz(z)];return;}
    for(int v=rem&g[x];v;v&=v-1){int y=__builtin_ctz(v);self(self,y,rem^(1<<y),m|bit[x][y]);}
   };go(go,st,all,0);
  }
  for(int i=1;i<k;i++)if(counts[0][i]==1){
   unique++;if(counts[2][i])leak++;
   bool expands=true; int must=1<<3;
   vector<int> p0(red.rbegin(),red.rend()-1);int x=3;
   for(int z=0;z+2<(int)p0.size();z++){
      int u=p0[z],v=p0[z+1];
      if((g[x]>>u&1)&&!((u==red[i]&&v==red[i+1])||(v==red[i]&&u==red[i+1])))must|=1<<v;
   }
   for(int ss=all;ss;ss=(ss-1)&all){
    if((ss&must)!=must||(ss&g[0])||(ss&g[1]&~(1<<3)))continue;
    int neigh=0;
    for(int z=ss;z;z&=z-1)neigh|=g[__builtin_ctz(z)];
    neigh&=(all|1<<2)&~(ss|1<<red[i]|1<<red[i+1]);
    if(!(neigh&~((ss<<1)|(ss>>1)|((ss>>(k+2)&1)<<2)))) { expands=false;break; }
   }
   if(expands)passes++; else if(k==5){printf("miss j=%d mark=%d,%d B ",j,red[i],red[i+1]);for(int v:b)printf("%d, ",v);puts("");}
   vector<int> path(red.rbegin(),red.rend()-1);
   vector<vector<int>> q{path}; set<vector<int>> seen{path};
   bool reaches=false; vector<int> dist{0};
   for(int j=0;j<(int)q.size()&&!reaches;j++){
     auto p=q[j];int t=p.back();if(g[0]>>t&1){reaches=true;mx=max(mx,dist[j]);break;}
     for(int z=0;z+2<(int)p.size();z++){
       int u=p[z],v=p[z+1];
       if((g[t]>>u&1)&&!((u==red[i]&&v==red[i+1])||(v==red[i]&&u==red[i+1]))){
        auto np=p;reverse(np.begin()+z+1,np.end());if(seen.insert(np).second){q.push_back(np);dist.push_back(dist[j]+1);}
       }
     }
   }
   if(!reaches){
    printf("FAIL k=%d mk=%d,%d rr=%d sw=%d leak=%d\n",k,red[i],red[i+1],counts[0][i],counts[1][i],counts[2][i]);
    for(int v:b)printf("%d,",v);puts("");for(auto p:q){for(int v:p)printf("%d,",v);puts("");}return 0;
   }
  }
 }while(next_permutation(l.begin(),l.end()));
 printf("k=%d decompositions=%lld fixed-singletons=%lld with-leak=%lld\n",k,n,unique,leak);printf("maxdist=%d expands=%d\n",mx,passes);fflush(stdout);
}
}
