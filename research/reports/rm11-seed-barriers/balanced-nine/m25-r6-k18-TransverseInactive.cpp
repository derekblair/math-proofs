#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using U=uint64_t;
using V=array<int,64>;
int C(int x,int y){return popcount(unsigned(x&y))%2?-1:1;}
int S(int a){for(int b:{6,-2,-10,-18}){if(a==b)return 1;if(a==-b)return -1;}return 0;}
struct Opt{int k,q,v;};
int main(int ac,char**av){
 assert(ac==7);
 const int k=atoi(av[1]),q=atoi(av[2]),p=atoi(av[3]),a=atoi(av[4]),z=atoi(av[5]),h=atoi(av[6]),e=1-2*h;
 assert(k==18&&q==0&&(p==13||p==15)&&a==0&&z==64&&h==0);
 array<int,64> F{};
 array<int,128> A{};
 char buf[8];assert(scanf("%7s",buf)==1);
 for(int&f:F)assert(scanf("%d",&f)==1);
 for(int i=0;i<64;i++)assert(scanf("%d",&A[i])==1);
 vector<int> Y;
 for(int y=0;y<128;y++)if(y<(y^z)&&(y<64||(y^z)<64))Y.push_back(y);
 int n=Y.size();assert(n==32||n==64);
 constexpr int off=18;
 array<U,64> allow[2]{};
 for(int i=0;i<n;i++){
  const int y=Y[i];
  for(int c=-p;c<=p;c+=2)for(int d=-(k-p);d<=k-p;d+=2){
   int s=S(A[y]-3*(c+d));
   if(!s||S(A[y^z]-3*e*(c-d))!=e*s)continue;
   allow[1][i]|=U(1)<<(c+off);allow[0][i]|=U(1)<<(d+off);
  }
 }
 vector<V> rows[2];
 long long nodes[2]{};
 for(int active=0;active<1;active++){
  const int K=active?p:k-p,Q=active?a:q-a;
  vector<int>X;
  vector<vector<Opt>>opts;
  for(int x=0;x<64;x++){
   int cap=0;
   for(int u=0;u<2;u++)if((C(x+64*u,z)==e)==bool(active))++cap;
   if(!cap||(!F[x]&&!Q))continue;
   X.push_back(x);
   opts.emplace_back();
   for(int c=0;c<=min(cap,K);c++){
    if(F[x])opts.back().push_back({c,0,F[x]*c});
    else if(c<=Q)for(int u=0;u<=c;u++)opts.back().push_back({c,c,2*u-c});
   }
  }
  vector<int> order(n);
  for(int j=0;j<n;j++)order[j]=j;
  sort(order.begin(),order.end(),[&](int i,int j){return popcount(allow[active][i])<popcount(allow[active][j]);});
  const int len=X.size();
  vector<U> table((len+1)*(K+1)*(Q+1)*n);
  auto at=[&](int i,int c,int q,int y)->U&{return table[(((i*(K+1))+c)*(Q+1)+q)*n+y];};
  for(int i=0;i<n;i++)at(len,0,0,i)=U(1)<<off;
  for(int i=len-1;i>=0;i--)for(int c=0;c<=K;c++)for(int q=0;q<=Q;q++)for(int y=0;y<n;y++){
   for(auto o:opts[i])if(o.k<=c&&o.q<=q){
    const int t=o.v*C(X[i],Y[y]);
    U u=at(i+1,c-o.k,q-o.q,y);
    at(i,c,q,y)|=t>=0?u<<t:u>>-t;
   }
  }
  set<V> seen;
  auto rec=[&](auto self,int i,int c,int q,V T)->void{
   ++nodes[active];
   for(int y:order){
    U u=at(i,c,q,y);
    const int t=T[y];
    u=t>=0?u<<t:u>>-t;
    if(!(u&allow[active][y]))return;
   }
   if(i==len){
    assert(!c&&!q);
    seen.insert(T);
    return;
   }
   for(auto o:opts[i]){
    if(o.k>c||o.q>q)continue;
    V U=T;
    for(int y=0;y<n;y++)U[y]+=o.v*C(X[i],Y[y]);
    self(self,i+1,c-o.k,q-o.q,U);
   }
  };
  rec(rec,0,K,Q,{});
  rows[active].assign(seen.begin(),seen.end());
  if(z==64){
   if(active)abort();
   fprintf(stderr,"inactive nodes %lld banks %zu\n",nodes[active],rows[active].size());
   for(auto const &v:rows[active]){
    for(int y=0;y<n;y++)printf("%s%d",y?" ":"",v[y]);
    puts("");
   }
   return 0;
  }
 }
 return 0;
}
