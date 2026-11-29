// Exact rim completion of the two fixed-C6 root charts (see FIXED-C6.md).
#include <array>
#include <set>
#include <numeric>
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
constexpr int MAXR=22,N=42; int nr,base;
using Adm=array<R,MAXR>;using Need=array<int,MAXR>;
array<U,N>A{};
int d[N][N],patch,owner[N];
unsigned long long nodes,leaves,hits;int hub,Dhub=0; int markFar=0;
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

pair<int,int> edge(int a,int b){return minmax(a,b);}
using H=vector<pair<int,int>>;
void attachRootTree(){
 A.fill(0);
 for(int i=1;i<=3;i++)add(0,i);
 for(int i=4;i<=9;i++)add(1+(i-4)/2,i);
}
void getDistances(){for(int i=0;i<N;i++)dist(i,d[i]);}
bool safe_base(int a,int b){
 U z=bit(a)|bit(b);
 return !path(a,b,3,z)&&!path(a,b,7,z)&&!badfar(a,b,2,z)&&!badfar(a,b,4,z)&&!badfar(a,b,5,z);
}
bool initRootC6(){
 base=21;nr=21;markFar=1;
 attachRootTree();
 int leaf[12]={10,11,12,13,10,14,15,16,17,18,19,20};
 for(int i=0;i<12;i++)add(4+i/2,leaf[i]);
 int fresh=base;
 for(int i=10;i<base;i++)for(int j=__builtin_popcountll(A[i]);j<3;j++){
  owner[fresh]=2;add(i,fresh++);
 }
 assert(fresh==42);getDistances();return true;
}
bool initNoRootC6(const H& horizontal,bool fold){
 base=22;nr=20;markFar=7;
 attachRootTree();
 for(int j=10;j<=21;j++)add(4+(j-10)/2,j);
 for(auto [a,b]:horizontal){
  a+=10;b+=10;
  if(!safe_base(a,b)||__builtin_popcountll(A[a])==3||__builtin_popcountll(A[b])==3)return false;
  add(a,b);
 }
 int fresh=base,merges[2]={-1,-1};
 for(int i=10;i<base;i++){
  int ns=3-__builtin_popcountll(A[i]);
  if(fold&&((i==18&&ns!=2)||((i==20||i==21)&&!ns)))return false;
  for(int j=0;j<ns;j++){
   if(fold&&j==0&&(i==20||i==21)){
    if(!safe_base(i,merges[i-20]))return false;
    add(i,merges[i-20]);
   }else {
    if(fold&&i==18)merges[j]=fresh;
    owner[fresh]=(i-10)/4;add(i,fresh++);
   }
  }
 }
 assert(fresh==N);getDistances();return true;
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
 for(hub=0;hub<nr;hub++){
  if(owner[hub+base]!=2)continue;
 for(Dhub=5;Dhub<=20;Dhub+=2){
  Need T{};
  for(int u=0;u<nr;u++)T[u]=3+(Dhub-3)*(hub==u)-__builtin_popcountll(A[u+base]);
  nodes=leaves=hits=0;
  solve(S,T);
  printf("patch %d hub %d degree %d nodes %llu leaves %llu diam-ok %llu\n",patch,hub,Dhub,nodes,leaves,hits);fflush(stdout);
  }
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
int main(int argc,char**argv){
 int variant=argc>1?atoi(argv[1]):-1;
 if(variant==-1||variant==0){
  patch=0;initRootC6();run();
 }
 vector<pair<int,int>> eligible;
 for(int a=0;a<12;a++)for(int b=a+1;b<12;b++)if(a/4!=b/4||a/4==2)eligible.push_back({a,b});
 if(variant==-1||variant==1){
  patch=1;
  for(auto e:eligible){
   if(!initNoRootC6({e},true))continue;
   printf("folded horizontal %d-%d\n",e.first,e.second);run();++patch;
  }
 }
 if(variant==-1||variant==2){
  patch=100;
  set<H> seen;
  auto ps=perms();
  for(size_t i=0;i<eligible.size();++i)for(size_t j=i+1;j<eligible.size();++j){
   H e{eligible[i],eligible[j]};
   if(seen.count(e))continue;
   for(auto p:ps){
    H h;
    for(auto [a,b]:e)h.push_back(edge(p.to[a],p.to[b]));
    sort(h.begin(),h.end());seen.insert(h);
   }
   if(!initNoRootC6(e,false))continue;
   printf("two horizontal %d-%d %d-%d\n",e[0].first,e[0].second,e[1].first,e[1].second);run();++patch;
  }
 }
}
