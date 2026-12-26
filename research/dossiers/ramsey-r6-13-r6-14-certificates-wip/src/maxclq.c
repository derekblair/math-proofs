// [HP] exact clique search (Tomita MCQ-style greedy-colouring branch and bound), n<=512.
// usage: maxclq file k [subsetfile]
//   file: first line n, then n lines of n chars '0'/'1' (adjacency of the graph to search).
//   prints "FOUND v1 .. vk" (a clique of size k inside subset) or "NONE" (exact: no k-clique).
//   with k=0 prints "OMEGA w v1..vw" (maximum clique).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define W 8
typedef struct{uint64_t w[W];} bs;
static int n,K; static bs A[512]; static int best=0,bestc[512],cur[512];
static int popc(bs*a){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(a->w[i]);return c;}
static int empty(bs*a){for(int i=0;i<W;i++)if(a->w[i])return 0;return 1;}
static int found=0;
static void expand(bs P,int d){
  if(found) return;
  // greedy colouring of P
  int order[512],col[512],m=0; bs U=P; int c=0;
  while(!empty(&U)){c++; bs Q=U;
    while(!empty(&Q)){int i=0;while(!Q.w[i])i++; int v=i*64+__builtin_ctzll(Q.w[i]);
      Q.w[v>>6]&=~(1ULL<<(v&63)); U.w[v>>6]&=~(1ULL<<(v&63));
      for(int j=0;j<W;j++) Q.w[j]&=~A[v].w[j];
      order[m]=v; col[m]=c; m++;}}
  for(int idx=m-1;idx>=0;idx--){
    int target = K? K: best+1;
    if(d+col[idx] < target) return;
    int v=order[idx]; cur[d]=v;
    bs NP; for(int j=0;j<W;j++) NP.w[j]=P.w[j]&A[v].w[j];
    if(empty(&NP)){ if(d+1>best){best=d+1;memcpy(bestc,cur,sizeof(int)*(d+1)); if(K&&best>=K){found=1;return;}} }
    else expand(NP,d+1);
    if(found) return;
    P.w[v>>6]&=~(1ULL<<(v&63));
  }
}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); K=atoi(argv[2]); if(fscanf(f,"%d",&n)!=1) return 2;
  char*row=malloc(n+8);
  for(int i=0;i<n;i++){ if(fscanf(f,"%s",row)!=1) return 3; memset(&A[i],0,sizeof(bs));
    for(int j=0;j<n;j++) if(row[j]=='1'&&i!=j) A[i].w[j>>6]|=1ULL<<(j&63);}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){int a=(A[i].w[j>>6]>>(j&63))&1,b=(A[j].w[i>>6]>>(i&63))&1; if(a!=b){fprintf(stderr,"asymmetric %d %d\n",i,j);return 4;}}
  bs P; memset(&P,0,sizeof P);
  if(argc>3){FILE*g=fopen(argv[3],"r"); int v; while(fscanf(g,"%d",&v)==1) P.w[v>>6]|=1ULL<<(v&63); fclose(g);}
  else for(int i=0;i<n;i++) P.w[i>>6]|=1ULL<<(i&63);
  expand(P,0);
  if(K){ if(found){printf("FOUND");for(int i=0;i<K;i++)printf(" %d",bestc[i]);printf("\n");} else printf("NONE\n"); }
  else { printf("OMEGA %d",best); for(int i=0;i<best;i++)printf(" %d",bestc[i]); printf("\n"); }
  return 0;
}
