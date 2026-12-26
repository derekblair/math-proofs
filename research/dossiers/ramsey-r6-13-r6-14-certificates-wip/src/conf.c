// [HP] count monochromatic red K_s and blue K_t (capped) in a colouring file. usage: conf file s t [cap]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define W 4
typedef struct{uint64_t w[W];} bs; static bs R[256],B[256],*G; static long cnt,cap=100000000;
static int pc(bs*a){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(a->w[i]);return c;}
static void rec(bs P,int k){ if(cnt>=cap)return; if(k==0){cnt++;return;} if(pc(&P)<k)return;
 while(1){int i=0;while(i<W&&!P.w[i])i++; if(i==W)return; int v=i*64+__builtin_ctzll(P.w[i]); P.w[v>>6]&=~(1ULL<<(v&63)); if(pc(&P)+1<k)return; bs Q; for(int j=0;j<W;j++)Q.w[j]=P.w[j]&G[v].w[j]; rec(Q,k-1);}}
int main(int c,char**v){FILE*f=fopen(v[1],"r");int s=atoi(v[2]),t=atoi(v[3]); if(c>4)cap=atol(v[4]); int n; if(fscanf(f,"%d",&n)!=1)return 1; char r[300];
 for(int i=0;i<n;i++){if(fscanf(f,"%s",r)!=1)return 2; for(int j=0;j<n;j++) if(j!=i){ if(r[j]=='1') R[i].w[j>>6]|=1ULL<<(j&63); else B[i].w[j>>6]|=1ULL<<(j&63);}}
 bs P; memset(&P,0,sizeof P); for(int i=0;i<n;i++)P.w[i>>6]|=1ULL<<(i&63);
 cnt=0;G=R;rec(P,s); long a=cnt; cnt=0;G=B;rec(P,t); printf("n=%d red K%d=%ld blue K%d=%ld%s\n",n,s,a,t,cnt,cnt>=cap||a>=cap?" (capped)":""); return 0;}
