#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
bool hit(int d,int m){return (d+m<=8&&8<=d+2*m)||(d+m<=16&&16<=d+2*m)||(d+m<=32&&32<=d+2*m);}
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);
long long N[4]{},M[4]{},S[4]{};int n,k,z;
while(cin>>n>>k>>z){
 assert(n>0 && n<64 && k==5 && z==1);
 ++N[z];int f[64];vector<int> G[64];vector<pair<int,U>> qs;vector<int> single[6],Ep[6][6];vector<pair<int,int>> E;
 for(int u=0;u<n;u++){
  int d,v;cin>>f[u]>>d;while(d--){cin>>v;G[u].push_back(v);}
  int cnt=__builtin_popcount(f[u]);assert(cnt<=2&&cnt>=1);
  int a=__builtin_ctz(f[u]);
  if(cnt==1)single[a].push_back(u);
  else {int b=__builtin_ctz(f[u]&(f[u]-1));Ep[a][b].push_back(u);}
 }
 for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)if(Ep[a][b].size()){assert(Ep[a][b].size()==2);E.emplace_back(a,b);}
 vector<vector<int>> Rim(n);
 for(int u=0;u<n;u++)for(int v:G[u]){
   if(__builtin_popcount(f[u]&f[v])==1)Rim[u].push_back(v);
 }
 int comp[64],nr=0;fill(begin(comp),end(comp),-1);
 for(int u=0;u<n;u++){assert(Rim[u].size()==2);if(comp[u]>=0)continue;
  int a=-1,v=u;do{comp[v]=nr;int w=Rim[v][0]==a?Rim[v][1]:Rim[v][0];a=v;v=w;}while(v!=u);
  nr++;
 }
 vector<int> colors_ok;
 for(int c=0;c<(1<<nr);c++){
  bool ok=true;
  for(auto[a,b]:E){
   int x=c>>comp[Ep[a][b][0]]&1,y=c>>comp[Ep[a][b][1]]&1;
   int d=min(b-a,k-(b-a));
   if(d==1){if(x==y)ok=false;}
   else if(d==2){if(x||y)ok=false;} // short high chord; 1 denotes low
   else if(x!=y)ok=false;
  }
  if(ok)colors_ok.push_back(c);
 }
 if(colors_ok.empty())continue;
 for(int i=0;i<n;i++){auto rec=[&](auto& self,int u,int d,int b,U s)->void{
  if(d>=3&&u>b&&find(G[u].begin(),G[u].end(),i)!=G[u].end())qs.push_back({d,s});
  if(d>=32)return;
  for(int v:G[u])if(v>i&&!(s>>v&1))self(self,v,d+1,(d==1?v:b),s|1ull<<v);
 };rec(rec,i,1,-1,1ull<<i);}
 sort(qs.begin(),qs.end());qs.erase(unique(qs.begin(),qs.end()),qs.end());
 int deg[6]{},adj[6]{};
 for(auto [a,b]:E){deg[a]++;deg[b]++;adj[a]|=1<<b;adj[b]|=1<<a;}
 for(int word=0;word<(1<<k);word++){
  int T[6],need[6];bool ok=true;
  for(int i=0;i<k;i++)need[i]=T[i]=2-(word>>i&1);
  for(auto[a,b]:E)if(T[a]==1&&T[b]==1){ok=false;break;}
  if(!ok)continue;
  int et[6][6]{};
  auto ledger=[&](){
   for(int v=0;v<k;v++)if(T[v]==2&&deg[v]==3){
    vector<int> A;for(int u=0;u<k;u++)if(adj[v]>>u&1)A.push_back(u);
    vector<pair<int,int>> inside;for(int a:A)for(int b:A)if(a<b&&(adj[a]>>b&1))inside.emplace_back(a,b);
    if(inside.size()!=1)return false;
    auto[a,b]=inside[0];int c=A[0]+A[1]+A[2]-a-b;
    int x=et[v][a],y=et[v][b],t=et[v][c],s=et[a][b];
    if(T[a]+T[b]==3){if(!(x+y==1&&s==0&& (T[c]==2||t==0)))return false;}
    else if(T[a]+T[b]==4){
      if(T[c]==1){if(x+y!=0||t!=0||s!=1)return false;}
      else if(t!=1||x+y+s!=1)return false;
    }else return false;
   }
   return true;
  };
  auto possibleLow=[&](U m,int L){
   // At a low shared endpoint, the two adjacent rim edges see a single low face.
   // If both octagons are O2, opposite endpoints must both be unmarked.
   // If one is O1, its opposite endpoint must be unmarked.
   int p0[6]{}, canOrd[6]{}, two[6]{};
   for(int u=0;u<n;u++)if(L>>comp[u]&1){
    int fg=f[u];
    if(__builtin_popcount(fg)==2){
     int a=__builtin_ctz(fg),b=__builtin_ctz(fg&(fg-1));
     for(int w:Rim[u]){
      int i=__builtin_ctz(fg&f[w]);
      if((T[a]==T[b]||T[i]==1)&&(m>>w&1))return false;
     }
    }
    for(int w:Rim[u])if(w>u){
     int i=__builtin_ctz(f[u]&f[w]);if(T[i]!=2)continue;
     int t=(m>>u&1)+(m>>w&1);
     bool interior=__builtin_popcount(f[u])==1 && __builtin_popcount(f[w])==1;
     if(t==0){++p0[i];canOrd[i]+=interior;}
     if(t==2)++two[i]; // O2 cannot have any low double, even to a J neighbor.
    }
   }
   for(int i=0;i<k;i++)if(T[i]==2){
    if(two[i]||p0[i]>1+(deg[i]==2&&canOrd[i]>0))return false;
   }
   return true;
  };
  auto colors=[&](auto& self,int a,U m)->void{
   if(a==k){bool okay=false;for(int x:colors_ok)okay|=possibleLow(m,x);if(!okay)return;++M[z];for(auto [d,B]:qs)if(hit(d,__builtin_popcountll(m&B)))return;++S[z];
    if(S[z]<=10)cout<<"BAD "<<z<<" "<<N[z]<<" "<<m<<"\n";return;}
   int v=need[a],s=single[a].size();if(v<0||v>s)return;
   for(int b=0;b<(1<<s);b++)if(__builtin_popcount(unsigned(b))==v){
    U P=m;for(int j=0;j<s;j++)if(b>>j&1)P|=1ull<<single[a][j];
    self(self,a+1,P);
   }
  };
  auto endpoints=[&](auto& self,int j,U m)->void{
   if(j==(int)E.size()){if(ledger())colors(colors,0,m);return;}
   auto[a,b]=E[j];et[a][b]=et[b][a]=0;self(self,j+1,m);
   if(T[a]==2&&T[b]==2&&need[a]&&need[b]){
    --need[a];--need[b];et[a][b]=et[b][a]=1;
    for(int u:Ep[a][b])self(self,j+1,m|(1ull<<u));
    ++need[a];++need[b];et[a][b]=et[b][a]=0;
   }
  };endpoints(endpoints,0,0);
 }
}
assert(N[1]==4500 && M[1]==2726736 && S[1]==0);
cout<<"C5 endpoint and low rim exact: "<<N[1]<<" patches, "<<M[1]<<" masks, "<<S[1]<<" survivors\n";
}
