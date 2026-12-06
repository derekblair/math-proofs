// independent check of §T claims by exhaustive enumeration over unlabelled graphs from plain geng (graph6 on stdin)
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
static int n; static unsigned adj[16];
static unsigned P[9][16][16]; // P[j][a][b]: bit set if simple path with j vertices from a to b (j<=8)
static int cyc_len(int len){
  for(int s=0;s<n;s++){
    int sv[16]; unsigned vis[16],cand[16]; int top=0;
    sv[0]=s; vis[0]=1u<<s; cand[0]=adj[s]&~((2u<<s)-1);
    while(top>=0){
      int cur=sv[top];
      if(top==len-1){ if((adj[cur]>>s)&1) return 1; top--; continue; }
      if(!cand[top]){ top--; continue; }
      int w=__builtin_ctz(cand[top]); cand[top]&=cand[top]-1;
      top++; sv[top]=w; vis[top]=vis[top-1]|(1u<<w); cand[top]=adj[w]&~vis[top]&~((1u<<s)-1);
    }
  }
  return 0;
}
static void dfs(int s,int cur,unsigned vis,int len){
  P[len][s][cur]=1;
  for(unsigned c=adj[cur]&~vis;c;c&=c-1){int w=__builtin_ctz(c);dfs(s,w,vis|1u<<w,len+1);}
}
static int edges_in(unsigned set){int e=0;for(int a=0;a<n;a++) if((set>>a)&1) e+=__builtin_popcount(adj[a]&set);return e/2;}
int main(int argc,char**argv){
  int minE=atoi(argv[1]); // report only
  char line[256]; long tot=0,c8free=0,dense_free=0,withpair_strict=0,withpair_weak=0,A8=0,A8weak=0;
  long byE[40]={0};
  while(fgets(line,256,stdin)){
    n=line[0]-63; memset(adj,0,sizeof adj);
    int bits[200],nb=0,k=0; for(const char*p=line+1;*p&&*p!='\n';p++){int v=*p-63;for(int i=5;i>=0;i--)bits[nb++]=(v>>i)&1;}
    for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(bits[k++]){adj[i]|=1u<<j;adj[j]|=1u<<i;}
    tot++;
    int E=edges_in((1u<<n)-1); if(E<minE) continue;
    if(cyc_len(8)) continue; c8free++;
    int dense=0;
    if(n>=7){ for(unsigned S=0;S<(1u<<n);S++) if(__builtin_popcount(S)==7 && edges_in(S)>=18){dense=1;break;} }
    if(dense) continue; dense_free++; byE[E]++;
    memset(P,0,sizeof P);
    for(int s=0;s<n;s++) dfs(s,s,1u<<s,1);
    unsigned p7[16],p6[16]; // p7[a]: mask of b with 7-path a..b (a!=b); p6 likewise
    for(int a=0;a<n;a++){p7[a]=p6[a]=0;for(int b=0;b<n;b++) if(a!=b){ if(P[7][a][b])p7[a]|=1u<<b; if(P[6][a][b])p6[a]|=1u<<b; }}
    // edges list
    int ea[64],eb[64],ne=0; for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if((adj[a]>>b)&1){ea[ne]=a;eb[ne]=b;ne++;}
    // P7-free strict: no a!=b in S with 7-path. weak: no 7-vertex path with ALL vertices in S -> need set of vertices; compute per path via DFS vertex sets
    // weak reading: precompute list of vertex-sets of 7-vertex simple paths
    static unsigned pathsets[200000]; int nps=0;
    {
      // enumerate 7-vertex paths as vertex sets
      unsigned seen[512]; memset(seen,0,sizeof seen);
      // simple DFS collect sets
      int st[8]; 
      // iterative recursion via function pointers avoided: use nested loops via recursion lambda alternative
    }
    int okS[512],okSw[512];
    // weak: precompute sets by recursion
    unsigned sets7[512]; memset(sets7,0,sizeof sets7);
    {
      void rec(int cur,unsigned vis,int len){ if(len==7){sets7[vis]=1;return;} for(unsigned c=adj[cur]&~vis;c;c&=c-1){int w=__builtin_ctz(c);rec(w,vis|1u<<w,len+1);} }
      for(int s=0;s<n;s++) rec(s,1u<<s,1);
    }
    int maxfree=0,maxfreew=0;
    for(unsigned S=0;S<(1u<<n);S++){
      int ok=1; for(int a=0;a<n&&ok;a++) if(((S>>a)&1)&&(p7[a]&S)) ok=0; okS[S]=ok;
      int okw=1; for(unsigned X=0;X<(1u<<n);X++) if(sets7[X]&&((X&S)==X)){okw=0;break;} okSw[S]=okw;
      int c=__builtin_popcount(S); if(ok&&c>maxfree)maxfree=c; if(okw&&c>maxfreew)maxfreew=c;
    }
    if(maxfree>=8) A8++; if(maxfreew>=8) A8weak++;
    long np=0,npw=0;
    for(unsigned S=0;S<(1u<<n);S++) for(unsigned T=0;T<(1u<<n);T++){
      if(!(okS[S]&&okS[T])&&!(okSw[S]&&okSw[T])) continue;
      unsigned U=S|T; int cov=1; for(int e=0;e<ne;e++) if(!(((U>>ea[e])&1)||((U>>eb[e])&1))){cov=0;break;}
      if(!cov) continue;
      int bad=0; for(int p=0;p<n&&!bad;p++) if((S>>p)&1) if(p6[p]&T) bad=1; // p in S, p' in T, p!=p', 6-path (p6 excludes p==p')
      if(bad) continue;
      if(okS[S]&&okS[T]) np++;
      if(okSw[S]&&okSw[T]) npw++;
    }
    if(np) withpair_strict++; if(npw) withpair_weak++;
    if(np||npw||(maxfree>=8)){
      int deg[16]; for(int a=0;a<n;a++)deg[a]=__builtin_popcount(adj[a]);
      // hub test: exists 3-set covering all edges with the other 6 independent (= vertex cover of size 3)
      int hub3=0; for(unsigned H=0;H<(1u<<n);H++) if(__builtin_popcount(H)==3){int cov=1;for(int e=0;e<ne;e++) if(!(((H>>ea[e])&1)||((H>>eb[e])&1))){cov=0;break;} if(cov){hub3=1;break;}}
      printf("PAIRGRAPH e=%d pairs_strict=%ld pairs_weak=%ld maxP7free=%d maxP7free_weak=%d vc3=%d deg:",E,np,npw,maxfree,maxfreew,hub3);
      for(int a=0;a<n;a++)printf(" %d",deg[a]); printf(" g6=%s",line);
    }
  }
  printf("SUMMARY n=%d minE=%d total=%ld c8free=%ld densefree=%ld A>=8(strict)=%ld A>=8(weak)=%ld graphs_with_admissible_pair strict=%ld weak=%ld\n",n,minE,tot,c8free,dense_free,A8,A8weak,withpair_strict,withpair_weak);
  printf("dense-free C8-free by edge count:"); for(int e=0;e<40;e++) if(byE[e]) printf(" e%d:%ld",e,byE[e]); printf("\n");
}
