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
constexpr int MAXR=27,N=41; int nr,base;
using Adm=array<R,MAXR>;using Need=array<int,MAXR>;
array<U,N>A{};
int d[N][N],patch,owner[N];
unsigned long long nodes,leaves,hits;int hub; int markFar=7;
vector<vector<pair<int,int>>> clauses;
vector<pair<int,int>> deny[MAXR][MAXR];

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
 remove(S,u,v);for(auto [a,b]:deny[u][v])remove(S,a,b);--T[u];--T[v];add(u+base,v+base);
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
unsigned long long total=0,L=0,H=0,rows=0;
int tdeg(int x,int h4,int h5) {return (d[x][h4]==3)+2*(d[x][h5]==3);}
bool addcheck(int u,int v){
 if(!safe(u-base,v-base))return false;
 add(u,v);return true;
}
void run(const array<U,N>& pre, int off,int H4,int H5,E es,E fs){
 A=pre;base=off;nr=N-base;
 for(auto [i,j]:es)if(!addcheck(i,j))return;
 int cap[N]={0};
 for(int i=10;i<base;i++)cap[i]=3+(H4==i)+2*(H5==i)-__builtin_popcountll(A[i]);
 int v=base;
 for(auto [i,j]:fs){
  if(--cap[i]<0||--cap[j]<0)return;
  add(i,v); if(!addcheck(j,v++))return;
 }
 for(int i=10;i<base;i++){
  if(cap[i]<0)return;
  for(int j=0;j<cap[i];j++)add(i,v++);
 }
 assert(v==N);
 for(int i=0;i<N;i++)dist(i,d[i]);
 Adm S{};for(int i=0;i<nr;i++)for(int j=i+1;j<nr;j++)if(safe(i,j)){S[i]|=rb(j);S[j]|=rb(i);}
 // Pairwise forbidden edges, computed from concrete short cycles in the fixed base
 // plus two possible new edges. Reused throughout all hub assignments of this base.
 vector<pair<int,int>> cand;
 for(int i=0;i<nr;i++)for(int j=i+1;j<nr;j++)if(S[i]&rb(j))cand.push_back({i,j});
 for(auto &row:deny)for(auto &x:row)x.clear();
 // Take only the least ordered (D4,D5) hub labels under a certified
 // subgroup of the full labelled base graph automorphism group.
 vector<int> child[N]; string code[N];
 for(int i=0;i<N;i++)for(U r=A[i];r;){int j=take(r);if(d[0][i]+1==d[0][j])child[i].push_back(j);}
 for(int level=4;level>=0;level--)for(int i=0;i<N;i++)if(d[0][i]==level){
  sort(child[i].begin(),child[i].end(),[&](int a,int b){return code[a]<code[b];});
  code[i]="(";for(int j:child[i])code[i]+=code[j];code[i]+=")";
 }
 vector<array<int,N>> autos;
 for(int i=0;i<N;i++)for(int h=0;h<(int)child[i].size();h++)for(int k=h+1;k<(int)child[i].size();k++){
  int a=child[i][h],b=child[i][k];if(code[a]!=code[b])continue;
  array<int,N> p; iota(p.begin(),p.end(),0);
  auto swap=[&](auto &self,int u,int v)->void {
   p[u]=v;p[v]=u;
   for(size_t l=0;l<child[u].size();l++)self(self,child[u][l],child[v][l]);
  };
  swap(swap,a,b);
  if(p[0]!=0||p[1]!=1||(H4>=0&&p[H4]!=H4)||(H5>=0&&p[H5]!=H5)||set<int>(p.begin(),p.end()).size()!=N)continue;
  bool ok=true;
  for(int x=0;x<N;x++)for(int y=0;y<N;y++)if(bool(A[x]&bit(y))!=bool(A[p[x]]&bit(p[y])))ok=false;
  if(ok)autos.push_back(p);
 }
 bool vis[N][N]{},valid[N][N]{};
 for(int a=0;a<N;a++)for(int b=0;b<N;b++)if(!vis[a][b]){
  valid[a][b]=vis[a][b]=true;queue<pair<int,int>> q;q.push({a,b});
  while(!q.empty()){auto [i,j]=q.front();q.pop();
   for(auto &p:autos){int u=p[i],v=p[j];if(!vis[u][v]){vis[u][v]=true;q.push({u,v});}}
  }
 }
 bool setup=false;
 for(int h4=(H4<0?base:H4);h4<(H4<0?N:H4+1);h4++)
 for(int h5=(H5<0?base:H5);h5<(H5<0?N:H5+1);h5++){
  if(h4==h5||!valid[h4][h5])continue;
  if(min(d[1][h4],d[1][h5])<3)continue;
  if(H4<0&&H5<0&&(min(d[2][h4],d[2][h5])<3||min(d[3][h4],d[3][h5])<3))continue;
  bool ok=true;
  for(int x:{1,2,3})if(min(d[x][h4],d[x][h5])>=3){
   int t=tdeg(x,h4,h5),c5=0,c6=0;
   if((H4>=0||H5>=0)&&!t){ok=false;break;}
   auto rec=[&](auto& self,int u,int len,U seen)->void{
    if(len>=4&&(A[u]&bit(x))){if(len==4)c5++;else c6++;}
    if(len==5)return;
    for(U z=A[u]&~seen;z;){int v=take(z);self(self,v,len+1,seen|bit(v));}
   };
   rec(rec,x,0,bit(x));assert(c5%2==0&&c6%2==0);
   // C5 forces a2 (earlier losses zero); C6 only b3, as a2<=1.
   int K=(5+t-3*c5)/4;
   if(3*c5>5+t || c6/2>K*(K+1)/2){ok=false;break;}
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
   if(empty)return;
   for(size_t i=0;i<cand.size();i++){
    auto [a,b]=cand[i];add(a+base,b+base);
    for(size_t j=i+1;j<cand.size();j++){
     auto [c,d]=cand[j];
     if(!safe(c,d)){
      deny[a][b].push_back({c,d});deny[b][a].push_back({c,d});
      deny[c][d].push_back({a,b});deny[d][c].push_back({a,b});
     }
    }
    del(a+base,b+base);
   }
   setup=true;++patch;
   printf("patch %d hubnear %d %d",patch,H4,H5);
   for(auto [i,j]:es)printf(" h%d-%d",i,j);
   for(auto [i,j]:fs)printf(" f%d-%d",i,j);puts("");
  }
  Need T{};for(int i=0;i<nr;i++)T[i]=3+(base+i==h4)+2*(base+i==h5)-__builtin_popcountll(A[base+i]);
  hub=h4;nodes=leaves=hits=0;
  solve(S,T);++rows;total+=nodes;L+=leaves;H+=hits;
  printf("row %d %d nodes %llu leaf %llu good %llu\n",h4,h5,nodes,leaves,hits);fflush(stdout);
 }
}
vector<array<int,22>> perms(bool t0){
 vector<array<int,22>> ret;
 array<int,3> pi{0,1,2};
 do{
  if(!t0&&pi[0]!=0)continue;
  for(int s=0;s<512;s++){
   array<int,22> p{};
   for(int i=10;i<22;i++){
    int u=i-10,b=u/4,j=(u%4)/2,k=s>>(3*b);
    p[i]=10+4*pi[b]+2*(j^(k&1))+((u%2)^((k>>(1+j))&1));
   }
   ret.push_back(p);
  }
 }while(next_permutation(pi.begin(),pi.end()));
 return ret;
}
bool canonical(int a,int b,const E& e,const E& f,const vector<array<int,22>>& G){
 for(auto &p:G){
  int u=a<0?-1:p[a],v=b<0?-1:p[b];
  if(tie(u,v)<tie(a,b))return false;
  if(tie(u,v)>tie(a,b))continue;
  E x,y;
  for(auto [i,j]:e)x.push_back(minmax(p[i],p[j]));
  sort(x.begin(),x.end());
  if(x<e)return false;
  if(x>e)continue;
  for(auto [i,j]:f)y.push_back(minmax(p[i],p[j]));
  sort(y.begin(),y.end());
  if(y<f)return false;
 }
 return true;
}
int main(int argc,char** argv){
 int want=argc>1?atoi(argv[1]):-1;
 auto T=perms(true),Y=perms(false);
 E horizons{{-1,-1},{4,5},{6,7},{4,6},{6,8}};
 for(auto [aa,bb]:horizons){
  int h2=aa>=0;
  array<U,N> near{};
  A.fill(0);base=N;
  for(int i=1;i<=3;i++)add(0,i);
  for(int i=4;i<10;i++)add(1+(i-4)/2,i);
  if(h2&&!addcheck(aa,bb))continue;
  near=A;
  // Each child slot has its concrete L2 parent.
  vector<int> par;
  for(int i=4;i<10;i++)for(int j=0;j<3-__builtin_popcountll(A[i]);j++)par.push_back(i);
  vector<int> root(par.size());iota(root.begin(),root.end(),0);
  auto emit=[&](const vector<int>& Q,int b3){
   if(want>=0&&b3+3*h2!=want)return;
   int id=10, mapped[12], C[N]={0}, P[N]={0}; A=near;
   for(int i=0;i<(int)Q.size();i++){
    if(Q[i]==i){
     mapped[i]=id;C[id]=(par[i]-4)/2;P[id]=par[i];add(par[i],id++);
    }else{
     if(!addcheck(par[i],mapped[Q[i]]))return;
     C[mapped[Q[i]]]=-1;
    }
   }
   E all,fold;
   for(int i=10;i<id;i++)for(int j=i+1;j<id;j++){
    all.push_back({i,j});
    if(C[i]>=0&&C[i]==C[j]&&P[i]!=P[j])fold.push_back({i,j});
   }
   auto pre=A;
   for(int h4=-1;h4<id;h4++)for(int h5=-1;h5<id;h5++){
    if((h4>=0&&h4<10)||(h5>=0&&h5<10)||(h4>=0&&h4==h5))continue;
    int t=(h4>=0)+2*(h5>=0);
    if(!h2&&!b3&&t>0&&((h4>=10&&h4<14)||(h5>=10&&h5<14)))continue;
    if(!h2&&!b3&&!canonical(h4,h5,{}, {},t?Y:T))continue;
    int rem=5+t-6*h2-4*b3;
    if(rem<0)continue;
    for(int k=0;2*k<=rem;k++){
     E es,fs;
     auto ff=[&](auto &self,int start,int left)->void{
      if(!left){
       if(h2||b3||canonical(h4,h5,es,fs,t?Y:T))run(pre,id,h4,h5,es,fs);
       return;
      }
      for(int i=start;i<(int)fold.size();i++){
       fs.push_back(fold[i]);self(self,i,left-1);fs.pop_back();
      }
     };
     auto ee=[&](auto &self,int start,int left)->void{
      if(!left){
      if(!h2&&!b3&&t){
       if(es.empty())return;
       int m=0;
       if(h4>=0)m|=1<<((h4-10)/4);
       if(h5>=0)m|=1<<((h5-10)/4);
       for(auto [u,v]:es){
        if(u==h4||u==h5)m|=1<<((v-10)/4);
        if(v==h4||v==h5)m|=1<<((u-10)/4);
       }
       if(__builtin_popcount((unsigned)m)+(h4<0)+(h5<0)<3)return;
      }
      if(h2||b3||canonical(h4,h5,es,{},t?Y:T))ff(ff,0,rem-2*k);
      return;
     }
      for(int i=start;i<(int)all.size();i++){
       es.push_back(all[i]);self(self,i+1,left-1);es.pop_back();
      }
     };
     ee(ee,0,k);
    }
   }
  };
  emit(root,0);
  if(h2)continue;
  E pairs;
  for(int i=0;i<(int)par.size();i++)for(int j=i+1;j<(int)par.size();j++)
   if((par[i]-4)/2!=(par[j]-4)/2)pairs.push_back({i,j});
  for(int a=0;a<(int)pairs.size();a++){
   auto [i,j]=pairs[a];auto Q=root;Q[j]=i;if((i==0&&j==4)||(i==4&&j==8))emit(Q,1);
   for(int b=a+1;b<(int)pairs.size();b++){
    auto [u,v]=pairs[b];if(i==u||i==v||j==u||j==v)continue;
    Q[v]=u;emit(Q,2);Q[v]=v;
   }
   for(int k=j+1;k<(int)par.size();k++)
    if((par[k]-4)/2!=(par[i]-4)/2&&(par[k]-4)/2!=(par[j]-4)/2){
     Q[k]=i;emit(Q,2);Q[k]=k;
    }
  }
 }
 printf("TOTAL patches=%d rows=%llu nodes=%llu leaves=%llu hits=%llu\n",patch,rows,total,L,H);
}
