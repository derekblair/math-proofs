#include <stdint.h>
static inline int hit(int d,int m){
  return (d+m<=4 && 4<=d+2*m) || (d+m<=8 && 8<=d+2*m) || (d+m<=16 && 16<=d+2*m) || (d+m<=32 && 32<=d+2*m);
}
static int dfs(const uint64_t *G,uint64_t M,int s,int v,int len,int count,int second,uint64_t used,uint64_t after){
  if(len>=3 && v>second && (G[v] & (UINT64_C(1)<<s)) && hit(len,count))return 1;
  if(len+count>=32)return 0;
  uint64_t q=G[v] & after & ~used;
  while(q){
    int x=__builtin_ctzll(q);
    uint64_t b=UINT64_C(1)<<x; q^=b;
    if(dfs(G,M,s,x,len+1,count+!!(M & b),len==1 ? x:second,used|b,after))return 1;
  }
  return 0;
}
int hit_cycle(int n,const uint64_t *G,uint64_t M){
  for(int s=0;s<n-2;s++){
    uint64_t b=UINT64_C(1)<<s;
    if(dfs(G,M,s,s,1,!!(M & b),-1,b,~(b|(b-1))))return 1;
  }
  return 0;
}
