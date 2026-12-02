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
 int minF,minU;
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
#include <unordered_map>
#include <sstream>
unordered_map<uint64_t,bool> scoreMemo;
bool scoreFeasible(uint64_t M){
 constexpr int n=38,Q=38*37/2;
 if((M>>18&3)==3)return true;  // actual near-regular score sequence
 if(!(M&524287)||!(M>>19))return false; // mean 18.5 impossible
 if(auto v=scoreMemo.find(M);v!=scoreMemo.end())return v->second;
 bool A[n+1][Q+1]={};A[0][0]=true;
 for(int d=0;d<n;d++)if(M>>d&1){
  for(int k=n-1;k>=0;k--)for(int s=k*(k-1)/2;s<=min(Q,k*d);s++)if(A[k][s]){
   // Equal-degree run: interpolated old/new mass minus binomial prefix is concave,
   // so checking the right endpoint ensures every intermediate prefix.
   for(int j=1;k+j<=n&&s+j*d<=Q;j++){
    int K=k+j,S=s+j*d;
    if(S<K*(K-1)/2)break;
    A[K][S]=true;
   }
  }
  if(A[n][Q])break;
 }
 return scoreMemo.emplace(M,A[n][Q]).first->second;
}
uint64_t allowed(Calc& C,int mask){
 fill(C.arcmask,C.arcmask+N,0);
 for(int j=0;j<N-1;j++){
  auto [u,v]=C.E[j]; if(!(mask>>j&1))swap(u,v);C.arcmask[u]|=1<<v;
 }
 uint64_t M=((1ull<<38)-1);
 for(int u=0;u<N;u++){
  pair<int,int> A[N],B[N];int a=0,b=0;
  for(int v:C.G[u]){
   int d=2*(C.cap[u][v]-C.sz[u][v]);
   if(C.arcmask[u]>>v&1)B[b++]={d,C.sz[u][v]};
   else A[a++]={d,C.sz[u][v]};
  }
  int L=(C.lane(A,a)+1)/2,R=(C.lane(B,b)+1)/2;
  for(int k=L;k+R<=37;k++)M&=~(1ull<<k);
 }
 return M;
}
bool repair(Calc& c,uint64_t M){
 int si=__builtin_ctzll(M), so=37-(63-__builtin_clzll(M));
 int t=N-1-min(si,so), inks[N]={},same[N]={},Mleaves=0;
 if(t<0)return true;
 for(int x=0;x<N;x++)if(c.degN[x]==1){
  Mleaves|=1<<x;
  int p=c.G[x][0];bool inward=c.arcmask[x]>>p&1;
  inks[x]=inward?si:so;
  for(int w:c.G[p])if(bool(c.arcmask[p]>>w&1)==inward)same[x]|=1<<w;
 }
 if(t>__builtin_popcount((unsigned)Mleaves))return false;
 
 auto dfs=[&](auto&& self,int removed,int r)->bool{
  if(r>t)return true;
  for(int U=Mleaves&~removed;U;U&=U-1){
   int b=U&-U,x=__builtin_ctz((unsigned)b);
   int op=__builtin_popcount((unsigned)(same[x]&~removed));
   if(op>=N-r-inks[x]&&self(self,removed|b,r+1))return true;
  }
  return false;
 };
 return dfs(dfs,0,1);
}


// A high-degree induced set supporting a proper heart. Its opposite
// degree is only needed while placing the opposite leaf signs first.
bool highHeart(Calc& C,uint64_t M){
 constexpr int host=38,span=37;
 constexpr int cap[]={0,1,2,4,6,8,10,12,14,16,18,21,22,24,26,28,31,32,34,36};
 int in=0,out=0;
 for(int u=0;u<H;u++) for(int j=0;j<C.leafdeg[u];j++){
  if(C.arcmask[C.real[u]]>>C.leafids[u][j]&1)out++;else in++;
 }
 for(int sign:{-1,1}){
  int low=-1,high=-1;
  for(int i=0;i<host;i++)if(M>>i&1){
   int v=sign<0?i:span-i;
   if(v<N-1)low=max(low,v);else high=max(high,v);
  }
  if(high<0)continue;
  int guaranteed=host-(low>=0?2*low+1:0);
  int opposite=sign<0?out:in;
  if(guaranteed>=cap[H] && (!opposite||span-high>=H+opposite-1))return true;
 }
 return false;
}

// Rooted task precedence can be settled without testing any host. Every
// descendant's appropriate parent degree bounds its placement index.
bool deadlineHeart(Calc&C,int root,int role,int improved,int lo,int hi){
 int adj[H]={},candidate[H]={};
 auto dfs=[&](auto&& self,int u,int p)->int{
   int w=INT_MAX;
   if(p>=0){
    int sign=(C.arcmask[C.real[p]]>>C.real[u]&1)?1:-1;
    w=sign<0?lo:hi;
    if(p==root&&sign==role)w=max(w,improved);
   }
   for(int v:C.he[u])if(v!=p)w=min(w,self(self,v,u));
   adj[u]=w;
   return w;
 };
 dfs(dfs,root,-1);
 int k=0;
 for(int u=0;u<H;u++)if(u!=root)candidate[k++]=adj[u];
 sort(candidate,candidate+k);
 for(int i=0;i<k;i++)if(i+1>candidate[i])return false;
 return true;
}
// Returns true only when each possible Hall-deficient leaf-type subset
// has impossible internal semidegree quotas for a chosen greedy root.
bool heartHall(Calc&C,uint64_t M){
 if(!M)return true;
 const int lo=__builtin_ctzll(M),hi=37-(63-__builtin_clzll(M));
 if(highHeart(C,M))return true;
 struct Job{int u,s,k;};
 vector<Job> jobs;
 for(int u=0;u<H;u++){
  int x=C.real[u], in=0,out=0;
  for(int t=0;t<C.leafdeg[u];t++){
   int v=C.leafids[u][t];
   if(C.arcmask[x]>>v&1)out++;else in++;
  }
  if(in)jobs.push_back({u,-1,in});
  if(out)jobs.push_back({u,1,out});
 }
 const int J=jobs.size();
 assert(J>0&&J<=L);
 int highIn=1000,highOut=1000;
 for(int a=0;a<38;a++)if(M>>a&1){
   if(a>=19)highIn=min(highIn,a);
   if(37-a>=19)highOut=min(highOut,37-a);
 }
 if(highIn==1000||highOut==1000)return true; // average would contradict M
 for(int roleIndex=-1;roleIndex<2*H;roleIndex++){
  int uRole=-1,sRole=0,dRole=0;
  if(roleIndex<0){
   bool feasible=false;
   for(int root=0;root<H;root++)if(deadlineHeart(C,root,0,0,lo,hi)){feasible=true;break;}
   if(!feasible)continue;
  }else{
   uRole=roleIndex/2;sRole=(roleIndex%2)?1:-1;
   dRole=sRole<0?highIn:highOut;
   if(!deadlineHeart(C,uRole,sRole,dRole,lo,hi))continue;
  }
  bool ok=true;
  for(int q=1;q<(1<<J)&&ok;q++){
   int D=0,S[H]={},req[H]={},maxdeg=0;
   bool dual=false;
   for(int t=q;t;t&=t-1){
    int j=__builtin_ctz((unsigned)t);auto [u,z,k]=jobs[j];
    if(S[u]){dual=true;break;}
    S[u]=z;D+=k;
    req[u]=z<0?lo:hi;
    if(uRole==u&&sRole==z)req[u]=max(req[u],dRole);
    maxdeg=max(maxdeg,req[u]);
   }
   if(dual||maxdeg-(H-1)>=D)continue;
   int edge[H]={},used[H]={},positive=0;
   for(int u=0;u<H;u++)if(S[u])req[u]=max(0,req[u]-D+1);
   for(int u=0;u<H;u++)for(int v=u+1;v<H;v++){
    if(!S[u]&&!S[v])continue;
    int x=C.real[u],y=C.real[v];
    int arc=(C.arcmask[x]>>y&1)?1:(C.arcmask[y]>>x&1)?-1:0;
    if(arc){
     if(S[u]==arc)req[u]--;
     if(S[v]==-arc)req[v]--;
    }else if(S[u]&&S[u]==S[v]){
      edge[u]|=1<<v;edge[v]|=1<<u;used[u]++;used[v]++;
    }else{
      if(S[u])req[u]--;
      if(S[v])req[v]--;
    }
   }
   bool fail=false;
   for(int u=0;u<H;u++)if(req[u]>0){
    if(req[u]>used[u]){fail=true;break;}
    positive|=1<<u;
   }
   if(fail)continue;
   for(int z=positive;z;z=(z-1)&positive){
    int want=0,capacity=0;
    for(int t=z;t;t&=t-1){
     int u=__builtin_ctz((unsigned)t);
     want+=req[u]; capacity+=used[u]-__builtin_popcount((unsigned)(edge[u]&z&((1<<u)-1)));
    }
    if(want>capacity){fail=true;break;}
   }
   if(!fail)ok=false;
  }
  if(ok)return true;
 }
 return false;
}
int main(int ac,char**av){
 assert(ac>=3);ifstream f(av[1]),in(av[2]); vector<vector<pair<int,int>>> T;
 int i,u,v,m; long n=0,pass=0,repairPass=0;
 while(f>>u>>v){
  vector<pair<int,int>> E={{u,v}};
  for(int j=1;j<N-1;j++){assert(bool(f>>u>>v));E.emplace_back(u,v);}
  T.emplace_back(E);
 }
 int last=-1;Calc* C=nullptr;
 while(in>>i>>m){
  assert(i>=0&&i<int(T.size())&&i>=last);
  if(i!=last){delete C;C=new Calc(T[i],38,true);last=i;}
  n++;
  auto M=allowed(*C,m);
  if(!scoreFeasible(M))pass++;
  else if(heartHall(*C,M))repairPass++;
  else cout<<i<<' '<<m<<'\n';
 }
 delete C;
 cerr<<"HEART-HALL "<<n<<' '<<pass<<' '<<repairPass<<' '<<n-pass-repairPass<<' '<<scoreMemo.size()<<'\n';
}

