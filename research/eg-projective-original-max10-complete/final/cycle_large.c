#include <stdint.h>
typedef unsigned __int128 W;
static W bit(unsigned x){return (W)1<<x;}
static unsigned first(W x){
 uint64_t lo=(uint64_t)x;
 return lo?__builtin_ctzll(lo):64+__builtin_ctzll((uint64_t)(x>>64));
}
static int possible(int d,int m){
 const int z[4]={4,8,16,32};
 for(int i=0;i<4;i++)if(d+m<=z[i]&&z[i]<=d+2*m)return 1;
 return 0;
}
static int dfs(int s,int v,int l,int m,int second,W seen,W permitted,const W *G,W M){
 if(l>=3&&v>second&&(G[v]&bit(s))&&possible(l,m))return 1;
 if(l+m>=32)return 0;
 W N=G[v]&permitted&~seen;
 while(N){
  int x=first(N); W b=bit(x);N^=b;
  if(dfs(s,x,l+1,m+!!(M&b),l==1?x:second,seen|b,permitted,G,M))return 1;
 }
 return 0;
}
int hit_large(int n,const uint64_t* A,uint64_t ML,uint64_t MH){
 W G[128],M=((W)MH<<64)|ML;
 for(int i=0;i<n;i++)G[i]=((W)A[2*i+1]<<64)|A[2*i];
 for(int s=0;s<n-2;s++){
  W b=bit(s);
  if(dfs(s,s,1,!!(M&b),-1,b,~(b|(b-1)),G,M))return 1;
 }
 return 0;
}
