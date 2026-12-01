#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);
long long N[4]{}, M[4]{}, S[4]{};map<vector<int>,long long> log;
int n,j,rr;
while(cin>>n>>j>>rr){
 ++N[j];int f[40];vector<int> G[40];vector<pair<int,U>> qs;
 int edge[4][4][2],deg[4][4]{};memset(edge,-1,sizeof edge);
 for(int u=0;u<n;u++){int z,v;cin>>f[u]>>z;while(z--){cin>>v;G[u].push_back(v);}if(__builtin_popcount(f[u])==2){
 int a=__builtin_ctz(f[u]),b=__builtin_ctz(f[u]&(f[u]-1));
 assert(deg[a][b]<=1);edge[a][b][deg[a][b]++]=u;
 }}
 for(int i=0;i<n;i++){auto rec=[&](auto& self,int u,int d,int b,U s)->void{
  if(d>=3&&u>b&&find(G[u].begin(),G[u].end(),i)!=G[u].end())qs.push_back({d,s});
  if(d>=32)return;
  for(int v:G[u])if(v>i&&!(s>>v&1))self(self,v,d+1,(d==1?v:b),s|1ull<<v);
 };rec(rec,i,1,-1,1ull<<i);}
 sort(qs.begin(),qs.end());qs.erase(unique(qs.begin(),qs.end()),qs.end());
 for(int z=0;z<8;z++){
  int typ[4]={2,2-(z&1),2-((z>>1)&1),2-((z>>2)&1)};
  int need[4];copy(typ,typ+4,need);int rem[4]{};
  for(int u=0;u<n;u++)for(int a=0;a<4;a++)if(f[u]>>a&1)++rem[a];
  auto rec=[&](auto& self,int u,U s)->void{
   if(u==n){
    for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)if(deg[a][b]){
     assert(deg[a][b]==2);
     int t=(s>>edge[a][b][0]&1)+(s>>edge[a][b][1]&1);
     if(t>1||typ[a]+typ[b]-t<3)return;
    }
    ++M[j];
    for(auto [d,b]:qs){int m=__builtin_popcountll(s&b);if((d+m<=8&&8<=d+2*m)||(d+m<=16&&16<=d+2*m)||(d+m<=32&&32<=d+2*m))return;}
    ++S[j];
    if(j==1){
      vector<int> data{rr,typ[1],typ[2],typ[3]};
      for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)if(deg[a][b])data.push_back((s>>edge[a][b][0]&1)+(s>>edge[a][b][1]&1));
      vector<vector<int>> rim(n);
      for(int u=0;u<n;u++)for(int v:G[u])if(__builtin_popcount(f[u]&f[v]&7)==1)rim[u].push_back(v);
      U seen=0;vector<int> rLens;
      for(int a=0;a<n;a++)if(rim[a].size()&&!(seen>>a&1)){
       int p=-1,u=a,len=0;do{assert(rim[u].size()==2);seen|=1ull<<u;int v=rim[u][0]==p?rim[u][1]:rim[u][0];p=u;u=v;++len;}while(u!=a);
       rLens.push_back(len);
      }
      sort(rLens.begin(),rLens.end());data.insert(data.end(),rLens.begin(),rLens.end());
      ++log[data];
    }
    return;
   }
   bool no=true,yes=true;
   for(int a=0;a<4;a++)if(f[u]>>a&1){--rem[a];no&=(need[a]<=rem[a]);yes&=(need[a]>0&&need[a]-1<=rem[a]);}
   if(no)self(self,u+1,s);
   if(yes){for(int a=0;a<4;a++)if(f[u]>>a&1)--need[a];self(self,u+1,s|1ull<<u);for(int a=0;a<4;a++)if(f[u]>>a&1)++need[a];}
   for(int a=0;a<4;a++)if(f[u]>>a&1)++rem[a];
  };rec(rec,0,0);
 }
}
for(auto [a,c]:log){for(int z:a)cout<<z<<" ";cout<<": "<<c<<"\n";}
for(int j=1;j<=3;j++)cout<<j<<" "<<N[j]<<" "<<M[j]<<" "<<S[j]<<"\n";
}
