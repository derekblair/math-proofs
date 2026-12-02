#include <bits/stdc++.h>
using namespace std;
int n; unsigned adj[25]; long long leaf;
bool enters_c4(int u,int v){
 unsigned x=adj[u]&~(1<<v);
 while(x){int y=__builtin_ctz(x);x&=x-1;if(adj[y] & adj[v] & ~(1u<<u))return true;}return false;
}
bool cyc(int st,int v,unsigned used,int rem){
 if(rem==0)return adj[v]&(1u<<st);
 unsigned N=adj[v]&~used&~((1u<<st)-1);
 while(N){int u=__builtin_ctz(N);N&=N-1;if(cyc(st,u,used|(1u<<u),rem-1))return true;}return false;
}
bool path_for_new_C8(const int v,const int end,const unsigned used,const int rem) {
 if(rem==1)return adj[v]&(1u<<end);
 unsigned N=adj[v]&~used;
 while(N){int w=__builtin_ctz(N);N&=N-1;if(path_for_new_C8(w,end,used|(1u<<w),rem-1))return true;}
 return false;
}
bool multiple_surplus_edge(int v){
 if(__builtin_popcount(adj[v])<4)return false;
 unsigned left=adj[v];
 while(left){int w=__builtin_ctz(left);left&=left-1;if(__builtin_popcount(adj[w])>=4)return true;}
 return false;
}
bool go(int u,int v){
 if(u==n){leaf++;for(int i=0;i<n;i++)if((n>=8&&cyc(i,i,1u<<i,7))||(n>=16&&cyc(i,i,1u<<i,15)))return false;
   printf("FOUND n%d",n);for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(adj[x]&(1u<<y))printf(" %d-%d",x,y);puts(""); return true;}
 int deg=__builtin_popcount(adj[u]);
 int req=u<2?2:3;
 if(deg+(n-v)<req)return false;
 if(v==n){if(deg<req || (u<2 && deg!=2))return false;return go(u+1,u+2);}
 if(go(u,v+1))return true;
 // The unprocessed vertices have no edges to one another. Normalize the
 // choice of each new row to a prefix of every equal processed-neighbor group.
 const unsigned processed=(1u<<u)-1;
 for(int w=u+1;w<v;w++){
   if((adj[w]&processed)==(adj[v]&processed) && !(adj[u]&(1u<<w))) return false;
 }
 if((u<2&&deg>=2)||(v<2&&__builtin_popcount(adj[v])>=2)||enters_c4(u,v)||path_for_new_C8(u,v,(1u<<u)|(1u<<v),7))return false;
 adj[u]|=1u<<v;adj[v]|=1u<<u;
 bool r=!multiple_surplus_edge(u)&&!multiple_surplus_edge(v)&&go(u,v+1);
 adj[u]&=~(1u<<v);adj[v]&=~(1u<<u);
 return r;
}
int main(int argc,char**argv){
 int maxN=argc>1?atoi(argv[1]):13; if(maxN<6||maxN>24)return 2;
 for(n=(argc>2?atoi(argv[2]):6);n<=maxN;n++){
  leaf=0;bool ans=false;
  for(vector<pair<int,int>> seed : vector<vector<pair<int,int>>>{{{0,1},{0,2},{1,2}},{{0,1},{0,2},{1,3}},{{0,2},{0,3},{1,2},{1,4}},{{0,2},{0,3},{1,4},{1,5}}}){
   fill(adj,adj+n,0);
   for(auto [u,v]:seed){adj[u]|=1u<<v;adj[v]|=1u<<u;}
   if(go(2,3)){ans=true;break;}
  }
  printf("n=%d c4/c8free fixed-port degree-feasible tested for c16=%lld\n",n,leaf);fflush(stdout);if(ans)return 1;
 }
}
