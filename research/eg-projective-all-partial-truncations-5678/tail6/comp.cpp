#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);
long long N[4]{}, M[4]{}, S[4]{};
int n,j,rr;
while(cin>>n>>j>>rr){
 ++N[j];int f[40];vector<int> G[40];vector<pair<int,U>> qs;
 int edge[6][6][2],deg[6][6]{};memset(edge,-1,sizeof edge);
 for(int u=0;u<n;u++){int z,v;cin>>f[u]>>z;while(z--){cin>>v;G[u].push_back(v);}if(__builtin_popcount(f[u])>=2){
 for(int a=0;a<6;a++)if(f[u]>>a&1)for(int b=a+1;b<6;b++)if(f[u]>>b&1){
  assert(deg[a][b]<=1);edge[a][b][deg[a][b]++]=u;
 }
 }}
 vector<vector<int>> Rim(n);
 for(int u=0;u<n;u++)for(int v:G[u])if(__builtin_popcount(f[u]&f[v])==1)Rim[u].push_back(v);
 int rc[40],num=0;fill(begin(rc),end(rc),-1);
 for(int u=0;u<n;u++)if(rc[u]<0 && Rim[u].size()){
  int prev=-1,v=u;
  do{assert(Rim[v].size()==2);rc[v]=num;int w=Rim[v][0]==prev?Rim[v][1]:Rim[v][0];prev=v;v=w;}while(v!=u);
  ++num;
 }
 vector<int> cc;
 for(int c=1;c<(1<<num);c++){
  int F=0;for(int u=0;u<n;u++)if(rc[u]>=0&&(c>>rc[u]&1))F|=f[u];
  if(F==63)cc.push_back(c);
 }
 if(cc.empty())continue;
 for(int i=0;i<n;i++){auto rec=[&](auto& self,int u,int d,int b,U s)->void{
  if(d>=3&&u>b&&find(G[u].begin(),G[u].end(),i)!=G[u].end())qs.push_back({d,s});
  if(d>=32)return;
  for(int v:G[u])if(v>i&&!(s>>v&1))self(self,v,d+1,(d==1?v:b),s|1ull<<v);
 };rec(rec,i,1,-1,1ull<<i);}
 sort(qs.begin(),qs.end());qs.erase(unique(qs.begin(),qs.end()),qs.end());
 for(int z:{4,20,36}){
  int typ[6]={2-(z&1),2-((z>>1)&1),2-((z>>2)&1),2-((z>>3)&1),2-((z>>4)&1),2-((z>>5)&1)};
  int need[6];copy(typ,typ+6,need);int rem[6]{};
  for(int u=0;u<n;u++)for(int a=0;a<6;a++)if(f[u]>>a&1)++rem[a];
  auto can=[&](U s,int c){
   int p0[6]{};
   for(int u=0;u<n;u++)if(rc[u]>=0&&(c>>rc[u]&1)){
    if(__builtin_popcount(f[u])==2){
     int a=__builtin_ctz(f[u]),b=__builtin_ctz(f[u]&(f[u]-1));
     for(int v:Rim[u]){
      int i=__builtin_ctz(f[u]&f[v]);
      if((typ[a]==typ[b]||typ[i]==1)&&(s>>v&1))return false;
     }
    }
    for(int v:Rim[u])if(v>u){
     int i=__builtin_ctz(f[u]&f[v]);if(typ[i]!=2)continue;
     int t=(s>>u&1)+(s>>v&1);
     if(t==2)return false;
     if(t==0&&++p0[i]>1)return false;
    }
   }
   return true;
  };
  int et[6][6]{};
  auto admissible=[&](int u){
   for(int a=0;a<6;a++)if(f[u]>>a&1)for(int b=a+1;b<6;b++)if(f[u]>>b&1)
    if(typ[a]==1 || typ[b]==1 || et[a][b]) return false;
   return true;
  };
  auto change=[&](int u,int step){
   for(int a=0;a<6;a++)if(f[u]>>a&1)for(int b=a+1;b<6;b++)if(f[u]>>b&1)et[a][b]+=step;
  };
  auto rec=[&](auto& self,int u,U s)->void{
   if(u==n){
    for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(deg[a][b]){
     assert(deg[a][b]==2);
     int t=(s>>edge[a][b][0]&1)+(s>>edge[a][b][1]&1);
     if(t>1||typ[a]+typ[b]-t<3)return;
    }
    bool yes=false;for(int c:cc)yes|=can(s,c);if(!yes)return;
    ++M[j];
    for(auto [d,b]:qs){int m=__builtin_popcountll(s&b);if((d+m<=8&&8<=d+2*m)||(d+m<=16&&16<=d+2*m)||(d+m<=32&&32<=d+2*m))return;}
    ++S[j];
    return;
   }
   bool no=true,yes=true;
   for(int a=0;a<6;a++)if(f[u]>>a&1){--rem[a];no&=(need[a]<=rem[a]);yes&=(need[a]>0&&need[a]-1<=rem[a]);}
   if(no)self(self,u+1,s);
   if(yes&&admissible(u)){for(int a=0;a<6;a++)if(f[u]>>a&1)--need[a];change(u,+1);self(self,u+1,s|1ull<<u);change(u,-1);for(int a=0;a<6;a++)if(f[u]>>a&1)++need[a];}
   for(int a=0;a<6;a++)if(f[u]>>a&1)++rem[a];
  };rec(rec,0,0);
 }
}
for(int j=1;j<=3;j++)cout<<j<<" "<<N[j]<<" "<<M[j]<<" "<<S[j]<<"\n";
}
