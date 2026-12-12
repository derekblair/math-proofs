#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using G=array<unsigned,16>;
int lo(unsigned x){return __builtin_ctz(x);}
int bc(unsigned x){return __builtin_popcount(x);}
G add(G A,int n,unsigned N){A[n]=N;for(unsigned X=N;X;X&=X-1)A[lo(X)]|=1u<<n;return A;}
bool c8(const G&A,int n){
 if(n<8)return false;
 // Called after adding just vertex n-1 to a C8-free graph: search only cycles through that vertex.
 int root=n-1;
 auto go=[&](auto&&self,int v,unsigned Q,int d)->bool{
  if(d==7)return A[v]>>root&1;
  for(unsigned X=Q&A[v];X;X&=X-1)if(self(self,lo(X),Q^(X&-X),d+1))return true;
  return false;
 };
 return go(go,root,(1u<<root)-1,0);
}
bool covered(const G&J,unsigned M){for(unsigned X=M;X;X&=X-1)if(J[lo(X)]&M)return false;return true;}
int main(int argc,char**argv){
 const int C=atoi(argv[1]),sz=argc>2?atoi(argv[2]):5,D=argc>3?atoi(argv[3]):9,K=(1<<sz)-1;
 assert((sz==3&&C==3)||sz==5||(sz==6&&C==6));
 vector<pair<int,int>> E;unsigned bit[6][6]{};
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){bit[i][j]=bit[j][i]=1u<<E.size();E.push_back({i,j});}
 auto graph=[&](unsigned m,int s){G a{};for(int x=0;x<s;x++)for(int y=x+1;y<s;y++)if(m&bit[x][y])a[x]|=1<<y,a[y]|=1<<x;return a;};
 // Old masks are packed separately (5 labels).
 vector<pair<int,int>> O;unsigned ob[5][5]{};
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){ob[i][j]=ob[j][i]=1u<<O.size();O.push_back({i,j});}
 vector<int> p(sz);iota(p.begin(),p.end(),0);
 vector<vector<int>> P;
 do{P.push_back(p);}while(next_permutation(p.begin(),p.end()));
 set<unsigned> seen;
 vector<pair<unsigned,G>> Js;
 for(unsigned J=0;J<(1u<<E.size());J++){
  if(bc(J)!=C||seen.count(J))continue;
  bool valid=true;for(unsigned X=J;X;X&=X-1)if(E[lo(X)].second>=sz)valid=false;
  if(!valid)continue;
  G B=graph(J,sz);
  if(sz==5){
   unsigned com=1;for(int it=0;it<5;it++)for(int u=0;u<5;u++)if(com>>u&1)com|=B[u];
   if(com!=31)continue;
   for(int v=0;v<5;v++){
    unsigned X=31^(1u<<v);int x=lo(X);bool ok=false;
    for(unsigned M=B[x]&X;M;M&=M-1){
     unsigned R=X^(1u<<x)^(M&-M);if(B[lo(R)]&(R&(R-1)))ok=true;
    }
    if(!ok)valid=false;
   }
  }else if(sz==6){
   // Two triangles: each vertex's two neighbors are adjacent.
   valid=true;for(int x=0;x<6;x++)if(bc(B[x])!=2||!(B[lo(B[x])]&B[x]))valid=false;
  }
  if(!valid)continue;
  Js.push_back({J,B});
  for(auto&q:P){unsigned V=0;for(unsigned X=J;X;X&=X-1){auto [x,y]=E[lo(X)];V|=bit[q[x]][q[y]];}seen.insert(V);}
 }
 array<long long,11> rows{},surv{},jcases{};string line;
 while(getline(cin,line)){
  if(line.empty()||line[0]!='W')continue;
  istringstream f(line);char w;int n,delta,g;unsigned m;array<int,5> t,d{};
  assert(bool(f>>w>>n>>delta>>g>>m) && n==5 && delta==D && g==C && m<1024);
  for(auto &v:t)assert(bool(f>>v));
  int me=bc(m);
  for(unsigned X=m;X;X&=X-1){auto[x,y]=O[lo(X)];d[x]++;d[y]++;}
  array<int,5> id{0,1,2,3,4};
  // Avoid identical work for permuted G[U] and slacks.
  auto key=make_pair(m,t);bool canon=true;
  do{
   unsigned q=0;array<int,5>s{};for(int i=0;i<5;i++)s[id[i]]=t[i];
   for(unsigned X=m;X;X&=X-1){auto[x,y]=O[lo(X)];q|=ob[id[x]][id[y]];}
   if(make_pair(q,s)<key){canon=false;break;}
  }while(next_permutation(id.begin(),id.end()));
  if(!canon)continue;
  rows[me]++;bool found=false;
  int common[5][5]{}, trueCommon[5][5]{}, L[5]{};
  for(int x=0;x<5;x++)L[x]=D-t[x];
  for(int x=0;x<5;x++)for(int y=x+1;y<5;y++)if(!(m&ob[x][y])){
   common[x][y]=common[y][x]=max(0,min(L[x],L[y])-2);
   trueCommon[x][y]=trueCommon[y][x]=max(0,min(L[x]-t[y]+d[y],L[y]-t[x]+d[x])-2);
  }
  for(int b=0;b<5;b++)for(int x=0;x<5;x++)if(x!=b)
   for(int y=x+1;y<5;y++)if(y!=b){
    common[x][y]=common[y][x]=max(common[x][y],common[x][b]+common[y][b]-D+d[b]);
    trueCommon[x][y]=trueCommon[y][x]=max(trueCommon[x][y],trueCommon[x][b]+trueCommon[y][b]-D+d[b]);
   }
  for(auto &[j,J]:Js){
   vector<unsigned> cand[5];unsigned a[5]{};
   unsigned path[5][6]{};
   for(int v=0;v<sz;v++){
    auto dfs=[&](auto&&self,int u,unsigned R,int dep)->void{
     if(dep>=3)path[dep][v]|=1u<<u;
     if(dep==4)return;
     for(unsigned w=J[u]&R;w;w&=w-1)self(self,lo(w),R^(w&-w),dep+1);
    };
    dfs(dfs,v,K^(1u<<v),0);
   }
   auto joins=[&](unsigned X,unsigned Y,int len){
    for(;X;X&=X-1)if(path[len][lo(X)]&Y)return true;
    return false;
   };
   auto within=[&](const G&B,int,unsigned mask){
    if(bc(mask)>D)return false;
    for(unsigned z=mask;z;z&=z-1)if(bc(B[lo(z)])>=D)return false;
    return true;
   };
   auto sufficient=[&](G A,int n0,unsigned primary,unsigned mask,int need){
    if(need<=0)return true;
    vector<unsigned>M;for(unsigned z=0;z<=unsigned(K);z++)if(covered(J,K^(mask|z)))M.push_back(z|primary);
    // Three neighboring petals are enough for a necessary condition; all edge subsets safe.
    need=min(need,3);
    auto go=[&](auto&&self,G B,int n,size_t low)->bool{
     if(n==n0+need)return true;
     for(size_t i=low;i<M.size();i++){if(!within(B,n,M[i]))continue;G b=add(B,n,M[i]);if(!c8(b,n+1)&&self(self,b,n+1,i))return true;}
     return false;
    };
    return go(go,A,n0,0);
   };
   for(int u=0;u<5;u++)for(unsigned mask=0;mask<=unsigned(K);mask++){
    if(d[u]+bc(mask)>D)continue;
    G B=add(J,sz,mask);if(c8(B,sz+1))continue;
    if(sufficient(B,sz+1,1u<<sz,mask,D-t[u]-bc(mask)))cand[u].push_back(mask);
   }
   for(unsigned loss=m;;loss=(loss-1)&m){
    if(bc(loss)<=C+20-2*D-me){
     unsigned h=m^loss;
     auto go=[&](auto&&self,G B,int u)->bool{
      if(u==5){
       for(int x=0;x<5;x++)if(!sufficient(B,sz+5,1u<<(sz+x),a[x],D-t[x]-bc(a[x])))return false;
       for(int x=0;x<5;x++)for(int y=x+1;y<5;y++){
        int p=bc(a[x]&a[y]);
        int nx=max(0,L[x]-bc(a[x])),ny=max(0,L[y]-bc(a[y]));
        bool shortest=!(m&ob[x][y])&&joins(a[x],a[y],3);
        bool noCommon=joins(a[x],a[y],4);
        int sub=shortest?min(nx,ny):0;
        if(noCommon&&max({sub,trueCommon[x][y]-p,common[x][y]-p})>0)return false;
        if(nx>0&&ny>0&&max(nx,ny)>=2){
         int n=sz+5;
         unsigned rootx=1u<<(sz+x),rooty=1u<<(sz+y);
         bool hit=false;
         for(unsigned z=0;z<=unsigned(K)&&!hit;z++)if(covered(J,K^(a[x]|z))){
          unsigned Q=z|rootx;
          if(!within(B,n,Q))continue;
          G A=add(B,n,Q);if(c8(A,n+1))continue;
          for(unsigned w=0;w<=unsigned(K)&&!hit;w++)if(covered(J,K^(a[y]|w))){
           unsigned P=w|rooty;
           if(within(A,n+1,P)&&!c8(add(A,n+1,P),n+2))hit=true;
          }
         }
         if(!hit)return false;
        }
        if(nx>0&&ny>0&&!(m&ob[x][y])){
         const int nn=sz+5;
         unsigned rootx=1u<<(sz+x),rooty=1u<<(sz+y);
         auto validx=[&](unsigned z){return covered(J,K^(a[x]|z));};
         auto validy=[&](unsigned z){return covered(J,K^(a[y]|z));};
         bool hit=false;
         if(!noCommon)for(unsigned z=0;z<=unsigned(K)&&!hit;z++)if(validx(z)||validy(z)){
          unsigned Q=z|rootx|rooty;
          if(within(B,nn,Q)&&!c8(add(B,nn,Q),nn+1))hit=true;
         }
         if(!shortest)for(unsigned z=0;z<=unsigned(K)&&!hit;z++)if(validx(z)){
          unsigned Q=z|rootx;
          if(!within(B,nn,Q))continue;
          G A=add(B,nn,Q);if(c8(A,nn+1))continue;
          for(unsigned w=0;w<=unsigned(K)&&!hit;w++)if(validy(w)){
           unsigned P=w|rooty|(1u<<nn);
           if(within(A,nn+1,P)&&!c8(add(A,nn+1,P),nn+2))hit=true;
          }
         }
         if(!hit)return false;
        }
        int req=min(3,max({sub,trueCommon[x][y]-p,common[x][y]-p}));
        int both=min(req,max(0,trueCommon[x][y]-p));
        if(!req)continue;
        unsigned roots=(1u<<(sz+x))|(1u<<(sz+y));
        vector<unsigned> good;
        for(unsigned z=0;z<=unsigned(K);z++)if(covered(J,K^(a[x]|z))&&covered(J,K^(a[y]|z)))good.push_back(z|roots);
        auto test=[&](auto&&self,G A,int k,size_t low)->bool{
         if(k==req)return true;
         int n=sz+5+k;
         if(k>=both){
          if(!within(A,n,roots))return false;
          G V=add(A,n,roots);
          return !c8(V,n+1)&&self(self,V,k+1,0);
         }
         for(size_t i=low;i<good.size();i++){
          if(!within(A,n,good[i]))continue;
          G V=add(A,n,good[i]);
          if(!c8(V,n+1)&&self(self,V,k+1,i))return true;
         }
         return false;
        };
        if(!test(test,B,0,0))return false;
       }
       return true;
      }
      for(unsigned mask:cand[u]){
       unsigned N=mask;bool ok=true;
       for(int v=0;v<u;v++){
        if(m&ob[u][v])N|=1u<<(sz+v);
        if((h&ob[u][v])&&!covered(J,K^(mask|a[v]))){ok=false;break;}
       }
       if(!ok||!within(B,sz+u,N))continue;
       G A=add(B,sz+u,N);if(c8(A,sz+u+1))continue;
       a[u]=mask;if(self(self,A,u+1))return true;
      }
      return false;
     };
     if(go(go,J,0)){if(!found&&surv[me]<8){cout<<"W "<<me<<" "<<m<<" "<<j<<" "<<h;for(int x=0;x<5;x++)cout<<" "<<t[x];cout<<";";for(auto x:a)cout<<" "<<x;cout<<endl;}found=true;break;}
    }
    if(!loss)break;
   }
   if(found)jcases[me]++;
  }
  if(found)surv[me]++;
 }
 for(int m=0;m<=10;m++)if(rows[m])cout<<C<<" "<<sz<<" "<<m<<" "<<Js.size()<<" "<<rows[m]<<" "<<surv[m]<<" "<<jcases[m]<<endl;
}
