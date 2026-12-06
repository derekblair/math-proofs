// P(Q) for (3,4) (native, Neon review pending): returns 1 iff NO admissible pair (S,T) exists:
// S,T subsets of V(Q) (n<=10), no two vertices of S (resp. T) joined by a 7-vertex path, S|T a vertex cover,
// no p in S, p' in T, p != p', joined by a 6-vertex path.  Also returns A = max P7-free set size.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n; unsigned adj[16]; unsigned P7[16],P6[16];
static void dfs(int s,int x,unsigned seen,int len){
  if(len==6) P6[s]|=1u<<x; if(len==7){P7[s]|=1u<<x;return;}
  for(int y=0;y<n;y++) if((adj[x]>>y&1)&&!(seen>>y&1)) dfs(s,y,seen|1u<<y,len+1);
}
int pred(int *Aout){
  for(int i=0;i<n;i++){P6[i]=P7[i]=0;}
  for(int s=0;s<n;s++) dfs(s,s,1u<<s,1);
  int N=1<<n; static char fr[1<<16]; int A=0;
  for(int S=0;S<N;S++){int ok=1; for(int i=0;i<n&&ok;i++) if((S>>i&1)&&(P7[i]&S)) ok=0; fr[S]=ok; if(ok&&__builtin_popcount(S)>A)A=__builtin_popcount(S);}
  *Aout=A;
  for(int S=0;S<N;S++) if(fr[S]){
    unsigned X=0; for(int i=0;i<n;i++) if(S>>i&1) X|=P6[i]&~(1u<<i);
    // T must avoid X except possibly... p'=p allowed (same vertex): p' in S∩T fine if not P6 to other S vertex
    for(int T=0;T<N;T++) if(fr[T] && !(T&X)){
      unsigned C=S|T; int cov=1;
      for(int i=0;i<n&&cov;i++) if(!(C>>i&1) && (adj[i]&~C)) cov=0;
      if(cov) return 0;
    }
  }
  return 1;
}
int main(){ // stdin: lines "n e u v u v ..."
  char line[4096];
  while(fgets(line,sizeof line,stdin)){
    char*p=line; int e; n=strtol(p,&p,10); e=strtol(p,&p,10); memset(adj,0,sizeof adj);
    for(int k=0;k<e;k++){int u=strtol(p,&p,10),v=strtol(p,&p,10); adj[u]|=1u<<v; adj[v]|=1u<<u;}
    int A; int r=pred(&A); printf("%d %d\n",r,A);
  }
}
