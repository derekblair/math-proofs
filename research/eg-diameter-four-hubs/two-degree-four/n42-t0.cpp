// Exact rim completion of the two fixed-C6 root charts (see FIXED-C6.md).
#include <array>
#include <set>
#include <numeric>
#include <string>
#include <vector>
#include <queue>
#include <cstdint>
#include <cstdio>
#include <cassert>
#include <algorithm>
using namespace std;
using U=uint64_t;using R=uint32_t;
U bit(int i){return 1ULL<<i;}
R rb(int i){return 1U<<i;}
template<class T>int take(T&r){int x=__builtin_ctzll(r);r&=r-1;return x;}
constexpr int MAXR=24,N=42; int nr,base;
using Adm=array<R,MAXR>;using Need=array<int,MAXR>;
array<U,N>A{};
int d[N][N],patch,owner[N];
unsigned long long nodes,leaves,hits;int hub; int markFar=7;
vector<vector<pair<int,int>>> clauses;
void add(int u,int v){assert(u!=v&&!(A[u]&bit(v)));A[u]|=bit(v);A[v]|=bit(u);}
void del(int u,int v){A[u]^=bit(v);A[v]^=bit(u);}
bool path(int u,int v,int k,U seen){
 if(k==1)return A[u]&bit(v);
 for(U z=A[u]&~seen;z;){int w=take(z);if(path(w,v,k-1,seen|bit(w)))return true;}
 return false;
}
bool badfar(int u,int v,int k,U seen){
 if(k==1)return (A[u]&bit(v))&&(seen&markFar);
 for(U z=A[u]&~seen;z;){int w=take(z);if(badfar(w,v,k-1,seen|bit(w)))return true;}
 return false;
}
bool safe(int i,int j){
 const int x=i+base,y=j+base;U z=bit(x)|bit(y);
 return !path(x,y,3,z)&&!path(x,y,7,z);
}
void dist(int root,int*D){
 fill(D,D+N,99);D[root]=0;int Q[N],p=0,s=0;Q[s++]=root;
 while(p<s){int x=Q[p++];
  for(U r=A[x];r;){int y=take(r);if(D[y]==99){D[y]=D[x]+1;Q[s++]=y;}}
 }
}
void remove(Adm &S,int u,int v){S[u]&=~rb(v);S[v]&=~rb(u);}
bool insert(Adm &S,Need&T,int u,int v){
 if(!(S[u]&rb(v)))return false;
 if(!safe(u,v))return false;
 remove(S,u,v);--T[u];--T[v];add(u+base,v+base);
 for(int w:{u,v})if(!T[w]){
  R row=S[w];while(row)remove(S,w,take(row));
 }
 return true;
}
bool done(){
 for(int u=0;u<N;++u){int D[N];dist(u,D);if(*max_element(D,D+N)>4)return false;}
 return true;
}
void solve(Adm S,Need T){
 if(++nodes%1000000==0)fprintf(stderr,"patch %d hub %d nodes %llu\n",patch,hub,nodes);
 vector<pair<int,int>> added;
 auto cleanup=[&](){for(auto [u,v]:added)del(u+base,v+base);};
 vector<pair<int,int>> best;
 while(true){
  bool change=false;best.clear();size_t minsz=1000;
  for(int u=0;u<nr;u++)if(T[u]){
   int k=__builtin_popcount(S[u]);
   if(k<T[u]){cleanup();return;}
   if(k==T[u]){
    while(S[u]){
     int v=__builtin_ctz(S[u]);
     if(!insert(S,T,u,v)){cleanup();return;}
     added.push_back({u,v});
    }
    change=true;break;
   }
   if(k<minsz){
    minsz=k;best.clear();
    for(R r=S[u];r;)best.push_back({u,take(r)});
   }
  }
  if(change)continue;
  for(const auto&C:clauses){
   bool sat=false;
   vector<pair<int,int>>live;
   for(auto [u,v]:C){
    if(A[u+base]&bit(v+base)){sat=true;break;}
    if(S[u]&rb(v))live.push_back({u,v});
   }
   if(sat)continue;
   if(live.empty()){cleanup();return;}
   if(live.size()==1){auto [u,v]=live[0];
    if(!insert(S,T,u,v)){cleanup();return;}
    added.push_back({u,v});change=true;break;
   }
   if(live.size()<minsz){minsz=live.size();best=move(live);}
  }
  if(change)continue;
  if(best.empty()){
   ++leaves;
   if(done()){
    ++hits;
    printf("diam-ok");
    for(int u=0;u<N;u++)for(U r=A[u]&~(bit(u+1)-1);r;){int v=take(r);printf(" %d-%d",u,v);}
    puts("");fflush(stdout);
   }
   cleanup();return;
  }
  break;
 }
 for(auto [u,v]:best){
  if(S[u]&rb(v)){
   Adm ss=S;Need tt=T;
   if(insert(ss,tt,u,v)){solve(ss,tt);del(u+base,v+base);}
   remove(S,u,v);
  }
 }
 cleanup();
}


using H=vector<pair<int,int>>;
using Mask=unsigned;
Mask nearHub;
int actualEdges; int forcedOwner=-1;
bool allowed(int a,int b){
 U z=bit(a)|bit(b);
 return !path(a,b,3,z)&&!path(a,b,7,z);
}
bool init(Mask near,H horizontal,H merges){
 base=22;nr=N-base;nearHub=near;A.fill(0);
 for(int i=1;i<=3;i++)add(0,i);
 for(int i=4;i<=9;i++)add(1+(i-4)/2,i);
 for(int i=10;i<=21;i++)add(4+(i-10)/2,i);
 for(auto [a,b]:horizontal){
  a+=10;b+=10;
  if(!allowed(a,b))return false;
  add(a,b);
 }
 int cap[12],sum=0;
 for(int i=0;i<12;i++){
  cap[i]=3+(bool(near&(1u<<i)))-__builtin_popcountll(A[10+i]);
  if(cap[i]<0)return false;
  sum+=cap[i];
 }
 if(sum!=(int)(nr+merges.size()))return false;
 int fresh=base;
 for(auto [a,b]:merges){
  if(cap[a]<=0||cap[b]<=0)return false;
  cap[a]--;cap[b]--;
  add(10+a,fresh);
  if(!allowed(10+b,fresh))return false;
  owner[fresh]=a/4;add(10+b,fresh++);
 }
 for(int i=0;i<12;i++)for(int j=0;j<cap[i];j++){owner[fresh]=i/4;add(i+10,fresh++);}
 assert(fresh==N);
 for(int i=0;i<N;i++)dist(i,d[i]);
 return true;
}

bool canon[MAXR][MAXR];
void normalize(){
 for(auto &r:canon)for(bool &c:r)c=false;
 vector<int> ch[N];
 string shape[N];
 for(int i=0;i<N;i++)for(U z=A[i];z;){
  int j=take(z);if(d[0][i]+1==d[0][j])ch[i].push_back(j);
 }
 for(int k=4;k>=0;k--)for(int i=0;i<N;i++)if(d[0][i]==k){
  sort(ch[i].begin(),ch[i].end(),[&](int a,int b){return shape[a]<shape[b];});
  shape[i]="(";
  for(int j:ch[i])shape[i]+=shape[j];
  shape[i]+=")";
 }
 vector<array<int,MAXR>> gens;
 for(int i=0;i<N;i++)for(int a=0;a<(int)ch[i].size();a++)for(int b=a+1;b<(int)ch[i].size();b++)
  if(shape[ch[i][a]]==shape[ch[i][b]]) {

   array<int,N> all;
   iota(all.begin(),all.end(),0);
   auto swapTree=[&](auto& self,int x,int y)->void{
    all[x]=y;all[y]=x;
    for(int u=0;u<(int)ch[x].size();u++)self(self,ch[x][u],ch[y][u]);
   };
   swapTree(swapTree,ch[i][a],ch[i][b]);
   if(set<int>(all.begin(),all.end()).size()!=N)continue;
   bool ok=true;
   for(int x=0;x<N;x++)for(int y=0;y<N;y++)
    if(bool(A[x]&bit(y))!=bool(A[all[x]]&bit(all[y])))ok=false;
   for(int x=base;x<N;x++)if((owner[x]==forcedOwner)!=(owner[all[x]]==forcedOwner))ok=false;
   if(ok){
    array<int,MAXR> p;
    iota(p.begin(),p.end(),0);
    for(int x=base;x<N;x++)p[x-base]=all[x]-base;
    gens.push_back(p);
   }
 }
 bool seen[MAXR][MAXR]{};
 for(int i=0;i<nr;i++)for(int j=i+1;j<nr;j++)if(!seen[i][j]){
  canon[i][j]=true;seen[i][j]=true;
  queue<pair<int,int>> q;q.push({i,j});
  int cnt=0;
  while(!q.empty()){
   auto [a,b]=q.front();q.pop();++cnt;
   for(auto &p:gens){
    int x=min(p[a],p[b]),y=max(p[a],p[b]);
    if(!seen[x][y]){seen[x][y]=true;q.push({x,y});}
   }
  }
  printf("orbit hubs %d %d size %d\n",i,j,cnt);
 }
}
void run(){
 Adm S{};
 for(int i=0;i<nr;i++)for(int j=i+1;j<nr;j++)if(safe(i,j)){S[i]|=rb(j);S[j]|=rb(i);}
 clauses.clear();
 for(int u=0;u<N;u++)for(int v=u+1;v<N;v++)if(d[u][v]>4){
  int a=*min_element(d[u]+base,d[u]+N),b=*min_element(d[v]+base,d[v]+N);
  if(a+b<3)continue;
  vector<pair<int,int>> C;
  for(int i=0;i<nr;i++)for(int j=i+1;j<nr;j++)if((S[i]&rb(j))&&
   (d[u][i+base]+d[v][j+base]<=3||d[u][j+base]+d[v][i+base]<=3))C.push_back({i,j});
  clauses.push_back(move(C));
 }
 printf("patch %d clauses %zu\n",patch,clauses.size());fflush(stdout);
 int remaining=2-__builtin_popcount(nearHub);
 if(remaining==2)normalize();
 for(int a=-1;a<nr;a++)for(int b=-1;b<nr;b++){
  if(remaining==0 && (a!=-1||b!=-1))continue;
  if(remaining==1 && (a<0||b!=-1))continue;
  if(remaining==2&&!canon[a][b])continue;
  if(forcedOwner>=0&&(owner[a+base]!=forcedOwner||owner[b+base]!=forcedOwner))continue;
  if(remaining==2 && (a<0||b<=a))continue;
  Need T{};
  for(int u=0;u<nr;u++)T[u]=3+(u==a||u==b)-__builtin_popcountll(A[u+base]);
  nodes=leaves=hits=0;
  Adm SS=S; if(remaining==2)remove(SS,a,b);
  solve(SS,T);
  printf("patch %d hubs %d %d nodes %llu leaves %llu diam-ok %llu\n",patch,a,b,nodes,leaves,hits);fflush(stdout);
 }
}
struct Perm{array<int,12> to;};
vector<Perm> perms(){
 vector<Perm> ret;
 for(int sw=0;sw<2;++sw)for(int t=0;t<512;t++){
  Perm p;
  for(int b=0;b<3;b++)for(int v=0;v<4;v++){
   int i=v/2,j=v%2,k=t>>(3*b);
   int u=i^(k&1),w=j^((k>>(1+i))&1);
   int B=(sw&&b<2)?1-b:b;
   p.to[4*b+v]=4*B+2*u+w;
  }
  ret.push_back(p);
 }
 return ret;
}


bool initNearFold(){
 base=21;nr=21;nearHub=0;A.fill(0);
 for(int i=1;i<=3;i++)add(0,i);
 for(int i=4;i<=9;i++)add(1+(i-4)/2,i);
 int leaf[12]={10,11,12,13,10,14,15,16,17,18,19,20};
 for(int i=0;i<12;i++)add(4+i/2,leaf[i]);
 int fresh=21;
 for(int i=10;i<21;i++){
  int n=3-__builtin_popcountll(A[i]);
  for(int j=0;j<n;j++)add(i,fresh++);
 }
 assert(fresh==42);
 for(int i=0;i<N;i++)dist(i,d[i]);
 return true;
}
struct PP{array<int,12> t;};
vector<PP> syms(){
 vector<PP> p;
 array<int,3> bs{0,1,2};
 do{
  for(int mask=0;mask<512;++mask){
   PP q;
   for(int b=0;b<3;++b)for(int v=0;v<4;++v){
    int i=v/2,j=v%2,k=mask>>(b*3);
    q.t[4*b+v]=4*bs[b]+2*(i^(k&1))+(j^((k>>(1+i))&1));
   }
   p.push_back(q);
  }
 }while(next_permutation(bs.begin(),bs.end()));
 return p;
}
pair<int,int> ar(int a,int b){return minmax(a,b);}
int main(int argc,char**argv){
 int type=argc>1?atoi(argv[1]):-1;
 patch=0;
 auto display=[&](const H& e,const H& f){
  forcedOwner=-1;
  for(auto [a,b]:e)if(a/4==b/4){
   // At a W first-neighbor, each internal horizontal at x-L3 counts as a2=1.
   // Thus both hubs must lie in that cone, and another internal edge impossible.
   if(forcedOwner>=0)return;
   forcedOwner=a/4;
  }
  for(auto [a,b]:f)if(a/4==forcedOwner)return; // Its C6 would use b3>=1 in addition to a2.
  if(!init(0,e,f))return;
  printf("chart %d forcedOwner %d",patch,forcedOwner);
  for(auto [a,b]:e)printf(" hor%d-%d",a,b);
  for(auto [a,b]:f)printf(" merge%d-%d",a,b);
  puts("");run();++patch;
 };
 auto ps=syms();
 H eligible;
 for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)eligible.push_back({i,j});
 if(type<0||type==0){
  forcedOwner=-1;initNearFold();puts("chart 0 near-fold");run();++patch;
 }
 if(type<0||type==1){
  const H folds{{0,2},{4,6}};
  set<H> seen;
  for(auto q:eligible){
   H h{q};if(seen.count(h))continue;
   for(auto p:ps){
    H g;
    for(auto [a,b]:folds)g.push_back(ar(p.t[a],p.t[b]));
    sort(g.begin(),g.end());
    if(g==folds)seen.insert({ar(p.t[q.first],p.t[q.second])});
   }
   display(h,folds);
  }
 }
 if(type<0||type==2){
  set<H> seen;
  for(size_t i=0;i<eligible.size();i++)for(size_t j=i+1;j<eligible.size();j++){
   H e{eligible[i],eligible[j]};
   if(seen.count(e))continue;
   for(auto p:ps){
    H h;
    for(auto [a,b]:e)h.push_back(ar(p.t[a],p.t[b]));
    sort(h.begin(),h.end());seen.insert(h);
   }
   display(e,{});
  }
 }
}
