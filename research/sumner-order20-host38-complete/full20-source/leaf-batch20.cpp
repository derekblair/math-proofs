#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
constexpr int N=20;
#ifndef LEAF_COUNT
#define LEAF_COUNT 8
#endif
constexpr int L=LEAF_COUNT,H=N-L;
struct HT { vector<int> up[H]; int par[H][H]; vector<int> ch[H]; };
struct Calc {
 vector<int> G[N];
 vector<pair<int,int>> E;
 vector<int> he[H];
 int nH, idx[N], real[H], leafmat[H], leafdeg[H], leafids[H][L], degN[N], par[H][H];
 int cap[N][N], sz[N][N], indeg[H], outdeg[H], F[H], U[H], df[H],du[H], lit[H], arcmask[N], path[N], host, gamma_goal;
 int minF,minU,sufMass[H+1]; long long sufWays[H+1];
 long long all=0,dir=0,gam=0,open=0; int row=0;
 bool noDirect=false;
 static int capacity(int n,int leaves){
  constexpr int C[N]={0,1,2,4,6,8,10,12,14,16,18,21,22,24,26,28,31,32,34,36};
  if(n<=2)return n;
  if(leaves==2)return n+(n==3||n==5||n==7);
  if(leaves==3&&n>=5)return n+1;
  int w=min(C[n],3*(n+leaves)/2-3);
  if(n==13&&leaves<=4)w=min(w,22);
  if(n==12&&leaves<=5)w=min(w,20);
  if(n==11&&leaves<=6)w=min(w,19);
  return w;
 }
 pair<int,int> countSub(int u,int p){
  int n=1,leaves=int(degN[u]-int(p>=0)==0);
  for(int w:G[u])if(w!=p){auto j=countSub(w,u); n+=j.first; leaves+=j.second;}
  return {n,leaves};
 }
 void heartParent(int r,int u,int p){
  par[r][u]=p;
  for(int v:he[u])if(v!=p)heartParent(r,v,u);
 }
 Calc(vector<pair<int,int>> e,int t,bool no): E(e),host(t),gamma_goal(t-(19+L)),noDirect(no){
  nH=0;
  for(auto [u,v]:E){G[u].push_back(v);G[v].push_back(u);}
  for(int u=0;u<N;u++){degN[u]=int(G[u].size()); idx[u]=degN[u]>1?nH++:-1;if(idx[u]>=0)real[idx[u]]=u;}
  assert(nH==H);
  for(int u=0;u<H;u++){
   int x=real[u];
   leafdeg[u]=0;
   for(int v:G[x]){
    if(idx[v]>=0)he[u].push_back(idx[v]);
    else leafids[u][leafdeg[u]++]=v;
   }
   leafmat[u]=leafdeg[u]>0;
  }
  sufMass[H]=0;sufWays[H]=1;
  for(int j=H-1;j>=0;j--){sufMass[j]=sufMass[j+1]+leafdeg[j];sufWays[j]=sufWays[j+1]*(leafdeg[j]+1);}
  for(int r=0;r<H;r++)heartParent(r,r,-1);
  for(int u=0;u<N;u++)for(int v:G[u]){
   auto [n,l]=countSub(v,u);
   // A non-singleton root becomes a leaf of its own component iff it
   // had one child after excluding its sole parent edge.
   if(n>=2&&degN[v]==2)l++;
   sz[u][v]=n;cap[u][v]=capacity(n,l);
  }
 }
 void calcGamma(const int out[]){
  minF=minU=INT_MAX;
  for(int r=0;r<H;r++){
   int d=0,q=0,so=0,io=0,co=0,ci=0;
   df[r]=du[r]=0;
   for(int u=0;u<H;u++){
    int p=par[r][u], down=(p>=0&&(out[u]>>p&1)), up=(p>=0&&!down);
    int inc=indeg[u]-up, outs=outdeg[u]-down;
    assert(inc>=0&&outs>=0);
    d+=down;q+=up;
    so+=down&&inc==0;io+=up&&outs==0;
    co+=!down&&inc>0;ci+=!up&&outs>0;
    if(!inc)df[r]|=1<<u;
    if(!outs)du[r]|=1<<u;
   }
   F[r]=d+so-co;U[r]=q+io-ci;
   minF=min(minF,F[r]);minU=min(minU,U[r]);
  }
 }
 int lane(pair<int,int> J[N],int n){
  sort(J,J+n,[](auto a,auto b){return a.first>b.first;});
  int pref=0,mx=0;
  for(int j=0;j<n;j++){pref+=J[j].second;mx=max(mx,2*pref+J[j].first-1);}
  return mx;
 }
 bool direct(int n,int bits){
  pair<int,int> A[N],B[N];int a=0,b=0;
  for(int j=0;j<n;j++){
   int u=path[j];
   for(int v:G[u])if(!(bits>>v&1)){
    int o=2*(cap[u][v]-sz[u][v]);
    if(arcmask[u]>>v&1)B[b++]={o+n-1-j,sz[u][v]};
    else A[a++]={o+j,sz[u][v]};
   }
  }
  if(n+lane(A,a)+lane(B,b)<=host)return true;
  for(int R=arcmask[path[n-1]]&~bits;R;R&=R-1){
   int v=__builtin_ctz((unsigned)R);
   path[n]=v;
   if(direct(n+1,bits|(1<<v)))return true;
  }
  return false;
 }
 int minGamma(int I,int arr,int ars){
  int best=INT_MAX;
  if(minF+2*I<=gamma_goal||minU+2*(L-I)<=gamma_goal)return gamma_goal;
  for(int r=0;r<H;r++){
   int f=F[r]+2*I-__builtin_popcount((unsigned)(df[r]&arr));
   int g=U[r]+2*(L-I)-__builtin_popcount((unsigned)(du[r]&ars));
   best=min(best,min(f,g));
   if(arr>>r&1)best=min(best,f-1-int(indeg[r]+lit[r]>=2));
   if(ars>>r&1)best=min(best,g-1-int(outdeg[r]+leafdeg[r]-lit[r]>=2));
   if(best<=gamma_goal)return best;
  }
  return best;
 }
 void leafAssign(int i,int I,int arr,int ars,const int out[]){
  if(i<H && sufWays[i]>=16 && leafdeg[i]>0){
   const int hi=I+sufMass[i];
   if(minF+2*hi<=gamma_goal || minU+2*(L-I)<=gamma_goal){
    all+=sufWays[i];gam+=sufWays[i];return;
   }
   int A=INT_MAX,B=INT_MAX;
   for(int r=0;r<H;r++){
    int f=F[r]-__builtin_popcount((unsigned)(df[r]&arr));
    int g=U[r]-__builtin_popcount((unsigned)(du[r]&ars));
    A=min(A,f);B=min(B,g);
    // These leaf reroot credits may only increase in remaining choices.
    if(arr>>r&1){assert(r<i);A=min(A,f-1-int(indeg[r]+lit[r]>=2));}
    if(ars>>r&1){assert(r<i);B=min(B,g-1-int(outdeg[r]+leafdeg[r]-lit[r]>=2));}
   }
   auto floor2=[](int z){return z>=0?z/2:-((-z+1)/2);};
   const int left=floor2(gamma_goal-A),right=L-floor2(gamma_goal-B);
   if(max(I,left+1)>min(hi,right-1)){
    all+=sufWays[i];gam+=sufWays[i];return;
   }
  }
  if(i<H){
   for(int n=0;n<=leafdeg[i];n++){
    lit[i]=n;leafAssign(i+1,I+n,arr|(n?1<<i:0),ars|(n<leafdeg[i]?1<<i:0),out);
   }
   return;
  }
  all++;
  if(minGamma(I,arr,ars)<=gamma_goal){gam++;return;}
  fill(arcmask,arcmask+N,0);
  for(int u=0;u<H;u++){
   int x=real[u];
   for(int R=out[u];R;R&=R-1)arcmask[x]|=1<<real[__builtin_ctz((unsigned)R)];
   for(int j=0;j<leafdeg[u];j++){
    int v=leafids[u][j];if(j<lit[u])arcmask[v]|=1<<x;else arcmask[x]|=1<<v;
   }
  }
  if(!noDirect)for(int v=0;v<N;v++){
    path[0]=v;
    if(direct(1,1<<v)){dir++;return;}
  }
  open++;
  int mask=0;
  for(int j=0;j<N-1;j++)if(arcmask[E[j].first]>>E[j].second&1)mask|=1<<j;
  cout<<row<<' '<<mask<<'\n';
 }
 void run(int n){
  row=n;
  vector<pair<int,int>> ed;
  for(int u=0;u<H;u++)for(int v:he[u])if(u<v)ed.push_back({u,v});
  assert(ed.size()==H-1);
  // Any orientation lacking the first sign is the global reversal of one kept.
  for(int s=1;s<(1<<ed.size());s+=2){
   int out[H]={};
   fill(indeg,indeg+H,0);fill(outdeg,outdeg+H,0);
   for(int j=0;j<int(ed.size());j++){
    auto [u,v]=ed[j];if(!(s>>j&1))swap(u,v);
    out[u]|=1<<v;indeg[v]++;outdeg[u]++;
   }
   calcGamma(out);
   leafAssign(0,0,0,0,out);
  }
 }
};
int main(int ac,char**av){
 assert(ac>=2); ifstream f(av[1]); int m=ac>2?atoi(av[2]):38, limit=ac>3?atoi(av[3]):123867;
 long long all=0,gam=0,dir=0,miss=0;
 int num=0, u,v;
 while(num<limit&&f>>u>>v){
  vector<pair<int,int>> E={{u,v}};
  for(int j=1;j<N-1;j++){assert(bool(f>>u>>v));E.push_back({u,v});}
  Calc C(E,m,false); C.run(num++);
  all+=C.all;gam+=C.gam;dir+=C.dir;miss+=C.open;
  if(num%100==0)cerr<<num<<" all "<<all<<" gamma "<<gam<<" direct "<<dir<<" open "<<miss<<'\n';
 }
 assert(gam+dir+miss==all);
 cerr<<"COMPLETE "<<num<<' '<<all<<' '<<gam<<' '<<dir<<' '<<miss<<'\n';
}

