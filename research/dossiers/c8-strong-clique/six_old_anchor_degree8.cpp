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
using G=array<unsigned,28>;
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
 assert(sz==3&&C==3);
 vector<pair<int,int>> E;unsigned bit[6][6]{};
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){bit[i][j]=bit[j][i]=1u<<E.size();E.push_back({i,j});}
 auto graph=[&](unsigned m,int s){G a{};for(int x=0;x<s;x++)for(int y=x+1;y<s;y++)if(m&bit[x][y])a[x]|=1<<y,a[y]|=1<<x;return a;};
 // Old masks are packed separately (5 labels).
 vector<pair<int,int>> O;unsigned ob[6][6]{};
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){ob[i][j]=ob[j][i]=1u<<O.size();O.push_back({i,j});}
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
   unsigned com=1;for(int it=0;it<5;it++)for(int u=0;u<6;u++)if(com>>u&1)com|=B[u];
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
 array<long long,16> rows{},surv{},jcases{};string line;
 while(getline(cin,line)){
  if(line.empty()||line[0]!='W')continue;
  istringstream f(line);char w;int n,delta,g;unsigned m;array<int,6> t,d{};
  assert(bool(f>>w>>n>>delta>>g>>m) && n==6 && delta==D && g<=C && m<32768);
  for(auto &v:t)assert(bool(f>>v));
  int me=bc(m);
  for(unsigned X=m;X;X&=X-1){auto[x,y]=O[lo(X)];d[x]++;d[y]++;}
  array<int,6> id{0,1,2,3,4,5};
  // Avoid identical work for permuted G[U] and slacks.
  auto key=make_pair(m,t);bool canon=true;
  do{
   unsigned q=0;array<int,6>s{};for(int i=0;i<6;i++)s[id[i]]=t[i];
   for(unsigned X=m;X;X&=X-1){auto[x,y]=O[lo(X)];q|=ob[id[x]][id[y]];}
   if(make_pair(q,s)<key){canon=false;break;}
  }while(next_permutation(id.begin(),id.end()));
  if(!canon)continue;
  rows[me]++;bool found=false;
  int common[6][6]{}, trueCommon[6][6]{}, L[6]{};
  for(int x=0;x<6;x++)L[x]=D-t[x];
  for(int x=0;x<6;x++)for(int y=x+1;y<6;y++)if(!(m&ob[x][y])){
   common[x][y]=common[y][x]=max(0,min(L[x],L[y])-2);
   trueCommon[x][y]=trueCommon[y][x]=max(0,min(L[x]-t[y]+d[y],L[y]-t[x]+d[x])-2);
  }
  for(int b=0;b<6;b++)for(int x=0;x<6;x++)if(x!=b)
   for(int y=x+1;y<6;y++)if(y!=b){
    common[x][y]=common[y][x]=max(common[x][y],common[x][b]+common[y][b]-D+d[b]);
    trueCommon[x][y]=trueCommon[y][x]=max(trueCommon[x][y],trueCommon[x][b]+trueCommon[y][b]-D+d[b]);
   }
  for(auto &[j,J]:Js){
   vector<unsigned> cand[6];unsigned a[6]{};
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
    
    auto go=[&](auto&&self,G B,int n,size_t low)->bool{
     if(n==n0+need)return true;
     for(size_t i=low;i<M.size();i++){if(!within(B,n,M[i]))continue;G b=add(B,n,M[i]);if(!c8(b,n+1)&&self(self,b,n+1,i))return true;}
     return false;
    };
    return go(go,A,n0,0);
   };
   for(int u=0;u<6;u++)for(unsigned mask=0;mask<=unsigned(K);mask++){
    if(d[u]+bc(mask)>D)continue;
    G B=add(J,sz,mask);if(c8(B,sz+1))continue;
    if(sufficient(B,sz+1,1u<<sz,mask,D-t[u]-bc(mask)))cand[u].push_back(mask);
   }
   for(unsigned loss=m;;loss=(loss-1)&m){
    if(bc(loss)==C-g){
     unsigned h=m^loss;
     auto go=[&](auto&&self,G B,int u)->bool{
      if(u==6){
       for(int x=0;x<6;x++)if(!sufficient(B,sz+6,1u<<(sz+x),a[x],D-t[x]-bc(a[x])))return false;
       for(int x=0;x<6;x++)for(int y=x+1;y<6;y++){
        int p=bc(a[x]&a[y]);
        int nx0=max(0,L[x]-bc(a[x])),ny0=max(0,L[y]-bc(a[y]));
        int n=sz+6;
        unsigned X=1u<<(sz+x),Y=1u<<(sz+y);
        if(nx0>0&&ny0>0&&max(nx0,ny0)>=2){
         bool ok=false;
         for(unsigned z=0;z<=unsigned(K)&&!ok;z++)if(covered(J,K^(a[x]|z))&&within(B,n,z|X)){
          G A=add(B,n,z|X);if(c8(A,n+1))continue;
          for(unsigned w=0;w<=unsigned(K)&&!ok;w++)if(covered(J,K^(a[y]|w))&&within(A,n+1,w|Y))
           if(!c8(add(A,n+1,w|Y),n+2))ok=true;
         }
         if(!ok)return false;
        }
        if(nx0>0&&ny0>0&&!(m&ob[x][y])){
         bool ok=false;
         for(unsigned z=0;z<=unsigned(K)&&!ok;z++)
          if((covered(J,K^(a[x]|z))||covered(J,K^(a[y]|z)))&&within(B,n,z|X|Y))
           if(!c8(add(B,n,z|X|Y),n+1))ok=true;
         for(unsigned z=0;z<=unsigned(K)&&!ok;z++)if(covered(J,K^(a[x]|z))&&within(B,n,z|X)){
          G A=add(B,n,z|X);if(c8(A,n+1))continue;
          for(unsigned w=0;w<=unsigned(K)&&!ok;w++)if(covered(J,K^(a[y]|w))&&within(A,n+1,w|Y|(1u<<n)))
           if(!c8(add(A,n+1,w|Y|(1u<<n)),n+2))ok=true;
         }
         if(!ok)return false;
        }
        int nx=max(0,L[x]-bc(a[x])),ny=max(0,L[y]-bc(a[y]));
        bool shortest=!(m&ob[x][y])&&joins(a[x],a[y],3);
        bool noCommon=joins(a[x],a[y],4);
        int sub=shortest?min(nx,ny):0;
        if(noCommon&&max({sub,trueCommon[x][y]-p,common[x][y]-p})>0)return false;
        int req=min(3,max({sub,trueCommon[x][y]-p,common[x][y]-p}));
        int both=min(req,max(0,trueCommon[x][y]-p));
        if(!req)continue;
        unsigned roots=(1u<<(sz+x))|(1u<<(sz+y));
        vector<unsigned> good;
        for(unsigned z=0;z<=unsigned(K);z++)if(covered(J,K^(a[x]|z))&&covered(J,K^(a[y]|z)))good.push_back(z|roots);
        auto test=[&](auto&&self,G A,int k,size_t low)->bool{
         if(k==req)return true;
         int n=sz+6+k;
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
       // Anchor at a richest isolated old and retain its whole ambient peripheral row.
       int anchor=-1;
       for(int x=0;x<6;x++)if(!d[x]&&(anchor<0||L[x]>L[anchor]))anchor=x;
       if(anchor<0)return true;
       const int base=sz+6;
       unsigned bitq=1u<<(sz+anchor);
       int lower=max(0,L[anchor]-bc(a[anchor])),upper=D-bc(a[anchor]);
       int minshare[6]{},pref[6]{};
       for(int x=0;x<6;x++)if(x!=anchor){
        minshare[x]=max(0,common[x][anchor]-bc(a[x]&a[anchor]));
        pref[x]=max(0,L[x]-bc(a[x]));
       }
       for(int hh=lower;hh<=upper;hh++)for(int ss=hh;ss<=upper;ss++){
        unsigned trueMask=(1u<<hh)-1;
        unsigned cs[6]{};
        auto extend=[&](auto&&self,G A,int p,unsigned mn)->bool{
         for(int x=0;x<6;x++)if(x!=anchor && bc(cs[x])+ss-p<minshare[x])return false;
         if(p==ss){
          for(int x=0;x<6;x++)if(x!=anchor){
           int need=max(0,pref[x]-bc(cs[x]));
           unsigned force=(trueMask&~cs[x])<<base;
           if(need>=3&&bc(force)>=3)return false;
           auto test=[&](auto&&self,G C,int at,unsigned lo0)->bool{
            if(at==need)return true;
            for(unsigned z=lo0;z<=unsigned(K);z++)if(covered(J,K^(a[x]|z))){
             unsigned N=z|force|(1u<<(sz+x));
             if(!within(C,base+ss+at,N))continue;
             G E=add(C,base+ss+at,N);
             if(!c8(E,base+ss+at+1)&&self(self,E,at+1,z))return true;
            }
            return false;
           };
           if(!test(test,A,0,0))return false;
          }
          return true;
         }
         if(p==hh)mn=0;
         for(unsigned z=mn;z<(1u<<base);z++){
          if(z&bitq)continue;
          if(p<hh){
           if(!covered(J,K^(a[anchor]|(z&K))))continue;
           bool ok=true;
           for(int x=0;x<6;x++)for(int y=x+1;y<6;y++)if((h&ob[x][y])&&!(z&((1u<<(sz+x))|(1u<<(sz+y)))))ok=false;
           if(!ok)continue;
          }
          unsigned N=z|bitq;
          if(!within(A,base+p,N))continue;
          G V=add(A,base+p,N);if(c8(V,base+p+1))continue;
          for(int x=0;x<6;x++)if(z>>(sz+x)&1)cs[x]|=1u<<p;
          if(self(self,V,p+1,z))return true;
          for(int x=0;x<6;x++)cs[x]&=~(1u<<p);
         }
         return false;
        };
        if(extend(extend,B,0,0))return true;
       }
       return false;
      }
      for(unsigned mask:cand[u]){
       if(u==0 && mask!=((1u<<bc(mask))-1))continue; // J is a triangle.
       if(!m && u>0 && t[u]==t[u-1] && mask<a[u-1])continue;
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
     if(go(go,J,0)){if(!found){cout<<"W "<<me<<" "<<m<<" "<<j<<" "<<h;for(int x=0;x<6;x++)cout<<" "<<t[x];cout<<";";for(auto x:a)cout<<" "<<x;cout<<endl;}found=true;break;}
    }
    if(!loss)break;
   }
   if(found)jcases[me]++;
  }
  if(found)surv[me]++;
 }
 for(int m=0;m<=15;m++)if(rows[m])cout<<C<<" "<<sz<<" "<<m<<" "<<Js.size()<<" "<<rows[m]<<" "<<surv[m]<<" "<<jcases[m]<<endl;
}
