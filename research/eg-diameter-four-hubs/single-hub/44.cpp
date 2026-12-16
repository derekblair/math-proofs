// Exact rim completion of the two fixed-C6 root charts (see FIXED-C6.md).
#include <array>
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
constexpr int nr=22,base=22,N=44;
using Adm=array<R,nr>;using Need=array<int,nr>;
array<U,N>A{};
int d[N][N],patch,owner[N];
unsigned long long nodes,leaves,hits;int hub,Dhub=0;
vector<vector<pair<int,int>>> clauses;
void add(int u,int v){assert(u!=v&&!(A[u]&bit(v)));A[u]|=bit(v);A[v]|=bit(u);}
void del(int u,int v){A[u]^=bit(v);A[v]^=bit(u);}
bool path(int u,int v,int k,U seen){
 if(k==1)return A[u]&bit(v);
 for(U z=A[u]&~seen;z;){int w=take(z);if(path(w,v,k-1,seen|bit(w)))return true;}
 return false;
}
bool badfar(int u,int v,int k,U seen){
 if(k==1)return (A[u]&bit(v))&&(seen&7);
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
// Root 0. Far neighbors 1,2. Third neighbor 3.
// Charts 0,1,2: one L3 horizontal, C-internal, A-B, A-C.
// Chart 3: two double parents, shared L3 parent in C.
void init(int type){
 A.fill(0);
 for(int j=1;j<=3;j++)add(0,j);
 for(int j=4;j<=9;j++)add(1+(j-4)/2,j);
 for(int j=10;j<=21;j++)add(4+(j-10)/2,j);
 if(type==0)add(18,20);
 if(type==4)add(18,19);
 if(type==1)add(10,14);
 if(type==2)add(10,18);
 int fresh=22,merges[2]={-1,-1};
 for(int i=10;i<=21;i++){
  int ns=3-__builtin_popcountll(A[i]);
  for(int j=0;j<ns;j++){
   if(type==3&&j==0&&(i==20||i==21)){assert(merges[i-20]>=22);add(i,merges[i-20]);}
   else {
    if(type==3&&i==18)merges[j]=fresh;
    owner[fresh]=(i-10)/4;
    add(i,fresh++);
   }
  }
 }
 assert(fresh==44);
 for(int i=0;i<N;i++)dist(i,d[i]);
}
int main(int argc,char**argv){
 for(patch=0;patch<5;patch++){
  if(argc>1&&patch!=atoi(argv[1]))continue;
  init(patch);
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
   if(argc>2&&hub!=atoi(argv[2]))continue;
   if(owner[hub+base]!=2)continue;
 for(Dhub=5;Dhub<=21;Dhub+=2){
   Need T;
   for(int u=0;u<nr;u++)T[u]=3+(Dhub-3)*(hub==u)-__builtin_popcountll(A[u+base]);
   nodes=leaves=hits=0;
   solve(S,T);
   printf("patch %d hub %d degree %d nodes %llu leaves %llu diam-ok %llu\n",patch,hub,Dhub,nodes,leaves,hits);fflush(stdout);
  }
  }
 }
}
