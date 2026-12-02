#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int n; long long patch=0,colors=0,surv=0,pType[7]{},cType[7]{},sType[7]{};
 while(cin>>n){
  int ty,deg[6];cin>>ty;for(auto &x:deg)cin>>x;
  vector<vector<int>> g(n);
  vector<int> f(n);U m0,allowed;cin>>m0; int farr[6];for(auto &x:farr)cin>>x; cin>>allowed;
  for(int u=0;u<n;u++){
   int k;cin>>f[u]>>k;while(k--){int v;cin>>v;g[u].push_back(v);}
  }
  ++patch;++pType[ty];
  vector<pair<int,U>> cs;
  for(int a=0;a<n;a++){
   auto dfs=[&](auto& self,int u,U M,int d,int sec)->void{
    if(d>=3 && u>sec && find(g[u].begin(),g[u].end(),a)!=g[u].end())cs.push_back({d,M});
    if(d>=32)return;
    for(int v:g[u])if(v>a && !(M>>v&1))self(self,v,M|(1ull<<v),d+1,d>1?sec:v);
   };dfs(dfs,a,1ull<<a,1,-1);
  }
  sort(cs.begin(),cs.end());cs.erase(unique(cs.begin(),cs.end()),cs.end());
  vector<int>ids;
  array<int,6> need{},left{};
  for(int i=1;i<7;i++)need[i-1]=deg[i-1];
  for(int u=0;u<n;u++){
   if(f[u]&1){if(m0>>u&1)for(int i=1;i<7;i++)if(f[u]>>i&1)--need[i-1];continue;}
   ids.push_back(u);for(int i=1;i<7;i++)if(f[u]>>i&1)++left[i-1];
  }
  stable_sort(ids.begin(),ids.end(),[&](int u,int v){return __builtin_popcount(f[u])>__builtin_popcount(f[v]);});
  auto go=[&](auto& self,int p,U M)->void{
   if(p==int(ids.size())){
    for(int x:need)if(x)abort();
    int z=0;for(int i=0;i<6;i++)z|=((M>>farr[i])&1ull)<<i;
    if(!(allowed>>z&1ull))return;
    ++colors;++cType[ty];
    for(auto [d,b]:cs){int m=__builtin_popcountll(M&b);
      if((d+m<=8 && 8<=d+2*m)||(d+m<=16&&16<=d+2*m)||(d+m<=32&&32<=d+2*m))return;
    }
    ++surv;++sType[ty];if(surv<=100000)cout<<"BAD "<<patch<<" "<<M<<"\n";return;
   }
   int u=ids[p],s=f[u]>>1;
   for(int i=0;i<6;i++)if(s>>i&1)--left[i];
   bool zero=true,one=true;
   for(int i=0;i<6;i++)if(s>>i&1){zero&=need[i]<=left[i];one&=need[i]>0 && need[i]-1<=left[i];}
   if(zero)self(self,p+1,M);
   if(one){for(int i=0;i<6;i++)if(s>>i&1)--need[i];
    self(self,p+1,M|(1ull<<u));
    for(int i=0;i<6;i++)if(s>>i&1)++need[i];}
   for(int i=0;i<6;i++)if(s>>i&1)++left[i];
  };
  for(int i=0;i<6;i++)if(need[i]<0 || need[i]>left[i])goto inap;
  go(go,0,m0);
  inap:;
 }
 for(int t=0;t<7;t++)cout<<t<<" "<<pType[t]<<" "<<cType[t]<<" "<<sType[t]<<"\n";
 cout<<patch<<" "<<colors<<" "<<surv<<"\n";
}
