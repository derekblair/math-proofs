// Exact rim completion of the two fixed-C6 root charts (see FIXED-C6.md).
#include <array>
#include <set>
#include <numeric>
#include <string>
#include <tuple>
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
constexpr int MAXR=27,N=43; int nr,base;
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


using E=vector<pair<int,int>>;
using Key=tuple<int,int,E,E>;
set<Key> seen;
vector<array<int,12>> group;
unsigned long long total=0,L=0,H=0,rows=0;
int tdeg(int x,int h4,int h5) {return (d[x][h4]==3)+2*(d[x][h5]==3);}
bool addcheck(int u,int v){
 if(!safe(u-base,v-base))return false;
 add(u,v);return true;
}
void run(int H4,int H5,E es,E fs){
 sort(es.begin(),es.end());sort(fs.begin(),fs.end());
 for(auto&p:group){
  int a=H4<0?-1:p[H4], b=H5<0?-1:p[H5];
  if(tie(a,b)<tie(H4,H5))return;
  if(tie(a,b)>tie(H4,H5))continue;
  E e,f;
  for(auto [i,j]:es)e.push_back(minmax(p[i],p[j]));
  sort(e.begin(),e.end());
  if(e<es)return;
  if(e>es)continue;
  for(auto [i,j]:fs)f.push_back(minmax(p[i],p[j]));
  sort(f.begin(),f.end());
  if(f<fs)return;
 }
 A.fill(0);base=22;nr=N-base;
 for(int i=1;i<=3;i++)add(0,i);
 for(int i=4;i<10;i++)add(1+(i-4)/2,i);
 for(int i=10;i<22;i++)add(4+(i-10)/2,i);
 for(auto [i,j]:es)if(!addcheck(10+i,10+j))return;
 int cap[12];for(int i=0;i<12;i++)cap[i]=3+(H4==i)+2*(H5==i)-__builtin_popcountll(A[10+i]);
 int v=22;
 for(auto [i,j]:fs){
  if(--cap[i]<0||--cap[j]<0)return;
  add(10+i,v); if(!addcheck(10+j,v++))return;
 }
 for(int i=0;i<12;i++){
  if(cap[i]<0)return;
  for(int j=0;j<cap[i];j++)add(10+i,v++);
 }
 assert(v==N);
 for(int i=0;i<N;i++)dist(i,d[i]);
 Adm S{};for(int i=0;i<nr;i++)for(int j=i+1;j<nr;j++)if(safe(i,j)){S[i]|=rb(j);S[j]|=rb(i);}
 bool setup=false;
 for(int h4=(H4<0?22:10+H4);h4<(H4<0?N:11+H4);h4++)
 for(int h5=(H5<0?22:10+H5);h5<(H5<0?N:11+H5);h5++){
  if(h4==h5)continue;
  if(min(d[1][h4],d[1][h5])<3)continue;
  bool ok=true;
  for(int x:{1,2,3})if(min(d[x][h4],d[x][h5])>=3){
   int t=tdeg(x,h4,h5),c5=0,c6=0;
   if(!t){ok=false;break;}
   auto rec=[&](auto& self,int u,int len,U seen)->void{
    if(len>=4&&(A[u]&bit(x))){if(len==4)c5++;else c6++;}
    if(len==5)return;
    for(U z=A[u]&~seen;z;){int v=take(z);self(self,v,len+1,seen|bit(v));}
   };
   rec(rec,x,0,bit(x));assert(c5%2==0&&c6%2==0);
   // C5 forces a2 (earlier losses zero); C6 only b3, as a2<=1.
   if(3*c5+2*c6>3+t){ok=false;break;}
  }
  if(!ok)continue;
  if(!setup){
   clauses.clear();bool empty=false;
   for(int u=0;u<N;u++)for(int v=u+1;v<N;v++)if(d[u][v]>4){
    int a=*min_element(d[u]+base,d[u]+N),b=*min_element(d[v]+base,d[v]+N);
    if(a+b<3)continue;
    vector<pair<int,int>> C;
    for(int i=0;i<nr;i++)for(int j=i+1;j<nr;j++)if((S[i]&rb(j))&&
     (d[u][i+base]+d[v][j+base]<=3||d[u][j+base]+d[v][i+base]<=3))C.push_back({i,j});
    if(C.empty())empty=true;
    clauses.push_back(move(C));
   }
   if(empty)return;setup=true;++patch;
   printf("patch %d hubnear %d %d",patch,H4,H5);
   for(auto [i,j]:es)printf(" h%d-%d",i,j);
   for(auto [i,j]:fs)printf(" f%d-%d",i,j);puts("");
  }
  Need T{};for(int i=0;i<nr;i++)T[i]=3+(22+i==h4)+2*(22+i==h5)-__builtin_popcountll(A[22+i]);
  hub=h4;nodes=leaves=hits=0;
  solve(S,T);++rows;total+=nodes;L+=leaves;H+=hits;
  printf("row %d %d nodes %llu leaf %llu good %llu\n",h4,h5,nodes,leaves,hits);fflush(stdout);
 }
}
int main(){
 for(int sw=0;sw<2;sw++)for(int s=0;s<512;s++){
  array<int,12> p;
  for(int i=0;i<12;i++){int b=i/4,k=s>>(3*b),j=(i%4)/2;p[i]=4*((sw&&b>0)?3-b:b)+2*(j^(k&1))+((i%2)^((k>>(1+j))&1));}
  group.push_back(p);
 }
 E all,fold;
 for(int i=0;i<12;i++)for(int j=i+1;j<12;j++){
  all.push_back({i,j});if(i/4==j/4&&i/2!=j/2)fold.push_back({i,j});
 }
 for(int h4=-1;h4<12;h4++)for(int h5=-1;h5<12;h5++){
  if((h4>=0&&h4<4)||(h5>=0&&h5<4)||h4==h5)continue;
  int def=3+(h4>=0)+2*(h5>=0);
  for(int a=1;2*a<=def;a++){
   E e,f;
   auto ff=[&](auto& self,int pos,int k)->void{
    if(!k){run(h4,h5,e,f);return;}
    for(int j=pos;j<(int)fold.size();j++){f.push_back(fold[j]);self(self,j,k-1);f.pop_back();}
   };
   auto ee=[&](auto& self,int pos,int k)->void{
    if(!k){
     int mask=0;
     if(h4>=0)mask|=1<<(h4/4);
     if(h5>=0)mask|=1<<(h5/4);
     for(auto [u,v]:e){
      if(v==h4||v==h5)mask|=1<<(u/4);
      if(u==h4||u==h5)mask|=1<<(v/4);
     }
     if(__builtin_popcount((unsigned)mask)+(h4<0)+(h5<0)>=3)ff(ff,0,def-2*a);
     return;
    }
    for(int j=pos;j<(int)all.size();j++){e.push_back(all[j]);self(self,j+1,k-1);e.pop_back();}
   };
   ee(ee,0,a);
  }
 }
 printf("TOTAL patches=%d rows=%llu nodes=%llu leaves=%llu hits=%llu\n",patch,rows,total,L,H);
}
