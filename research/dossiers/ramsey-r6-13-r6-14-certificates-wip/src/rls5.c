// [HP] Ramsey (s,t) repair local search with incremental conflict pool + colouring-bound clique enumeration.
// usage: rls3 in.txt s t secs seed out.txt copyvertex(-1 none) [evalcap] [tabu_base]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#define W 4
#define MAXP 400000
extern long EB;
typedef struct{uint64_t w[W];} bs;
static int n,S,T; static bs R[256],B[256]; static long evcap=3000; static int tb=7;
static unsigned long long rs=88172645463325252ULL; static inline unsigned long long rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static inline int pc(const bs*a){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(a->w[i]);return c;}
static inline int empty(const bs*a){for(int i=0;i<W;i++)if(a->w[i])return 0;return 1;}
static inline int get(const bs*a,int v){return (a->w[v>>6]>>(v&63))&1;}
static inline void setb(bs*a,int v){a->w[v>>6]|=1ULL<<(v&63);} static inline void clr(bs*a,int v){a->w[v>>6]&=~(1ULL<<(v&63));}
static bs*G; static long cnt,cap; static long nodes,budget=1L<<62; static int stk[16],base[16],nb,col0; 
static unsigned char pool[MAXP][12]; static unsigned char pcol[MAXP]; static int np=0; static int collect=0;
static void emit(int d){ if(collect&&np<MAXP){ for(int i=0;i<nb;i++) pool[np][i]=base[i]; for(int i=0;i<d;i++) pool[np][nb+i]=stk[i]; pcol[np]=col0; np++; } }
static void rec(bs P,int k,int d){
  if(cnt>=cap) return; if(++nodes>budget){cnt=cap;return;}
  if(k==0){cnt++; emit(d); return;}
  int order[256],col[256],m=0; bs U=P; int c=0;
  while(!empty(&U)){c++; bs Q=U; while(!empty(&Q)){int i=0;while(!Q.w[i])i++; int v=i*64+__builtin_ctzll(Q.w[i]);
      clr(&Q,v); clr(&U,v); for(int j=0;j<W;j++) Q.w[j]&=~G[v].w[j]; order[m]=v; col[m]=c; m++;}}
  for(int idx=m-1;idx>=0;idx--){ if(col[idx]<k) return; int v=order[idx]; stk[d]=v;
    bs NP; for(int j=0;j<W;j++) NP.w[j]=P.w[j]&G[v].w[j]; clr(&P,v);
    if(k==1){cnt++; emit(d+1); if(cnt>=cap) return; continue;}
    rec(NP,k-1,d+1); if(cnt>=cap) return; }
}
static long edge_count(int c,int u,int v,long cp,int coll){ bs*Gc=c?B:R; int k=c?T:S; bs P; for(int j=0;j<W;j++)P.w[j]=Gc[u].w[j]&Gc[v].w[j];
  G=Gc; cnt=0; cap=cp; nodes=0; budget=EB; base[0]=u; base[1]=v; nb=2; col0=c; collect=coll; rec(P,k-2,0); collect=0; return cnt;}
static long full(int coll,long cp){ long t=0; for(int c=0;c<2;c++){ bs P; memset(&P,0,sizeof P); for(int i=0;i<n;i++)setb(&P,i);
  G=c?B:R; cnt=0; cap=cp; nodes=0; budget=1L<<62; nb=0; col0=c; collect=coll; rec(P,c?T:S,0); t+=cnt;} collect=0; return t;}
static void flip(int u,int v){ if(get(&R[u],v)){clr(&R[u],v);clr(&R[v],u);setb(&B[u],v);setb(&B[v],u);} else {clr(&B[u],v);clr(&B[v],u);setb(&R[u],v);setb(&R[v],u);} }
static int tabu[256][256]; long EB=200000; long PH1=0;
static void save(const char*p){FILE*g=fopen(p,"w"); fprintf(g,"%d\n",n); for(int i=0;i<n;i++){for(int j=0;j<n;j++) fputc(get(&R[i],j)?'1':'0',g); fputc('\n',g);} fclose(g);}
static int has(int q,int u){int k=pcol[q]?T:S; for(int i=0;i<k;i++) if(pool[q][i]==u) return 1; return 0;}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); S=atoi(argv[2]); T=atoi(argv[3]); double secs=atof(argv[4]); rs^=atoll(argv[5])*0x9E3779B97F4A7C15ULL; const char*out=argv[6];
  int copy=argc>7?atoi(argv[7]):-1; if(argc>8) evcap=atol(argv[8]); if(argc>9) tb=atoi(argv[9]); if(argc>10) EB=atol(argv[10]); if(argc>11) PH1=atol(argv[11]);
  int n0; if(fscanf(f,"%d",&n0)!=1) return 2; char row[300];
  n=n0+(copy>=0?1:0);
  for(int i=0;i<n0;i++){ if(fscanf(f,"%s",row)!=1) return 3; for(int j=0;j<n0;j++) if(j!=i){ if(row[j]=='1') setb(&R[i],j); else setb(&B[i],j);} }
  if(copy>=0){ int x=n0; for(int j=0;j<n0;j++){ int red = (j==copy)? (int)(rnd()&1) : get(&R[copy],j);
      if(red){setb(&R[x],j);setb(&R[j],x);} else {setb(&B[x],j);setb(&B[j],x);} } }
  char bp[512]; snprintf(bp,512,"%s.best",out);
  clock_t t0=clock(); long it=0; np=0; long tot=full(1,MAXP); printf("start conflicts=%ld (pool %d)\n",tot,np); fflush(stdout);
  long best=1L<<60;
  while((double)(clock()-t0)/CLOCKS_PER_SEC<secs){
    if(np==0){ full(1,MAXP); if(np==0){ printf("VALID (pool-exact) at it=%ld\n",it); save(out); return 0; } }
    if(np<best){best=np; save(bp);}
    it++;
    int q=rnd()%np; int c=pcol[q], k=c?T:S; int bu=-1,bv=-1; long bd=1L<<60; int ties=0;
    for(int a=0;a<k;a++)for(int b=a+1;b<k;b++){ int u=pool[q][a],v=pool[q][b];
      if(it<PH1 && copy>=0 && u!=n-1 && v!=n-1) continue;
      long lose=edge_count(c,u,v,evcap,0); long gain=edge_count(1-c,u,v,evcap,0);
      long d=gain-lose; if(tabu[u][v]>it) d+=1000000000L;
      if(d<bd){bd=d;bu=u;bv=v;ties=1;} else if(d==bd && rnd()%(++ties)==0){bu=u;bv=v;} }
    // remove pool cliques of colour c containing edge (bu,bv)
    for(int p=0;p<np;){ if(pcol[p]==c && has(p,bu) && has(p,bv)){ np--; memcpy(pool[p],pool[np],12); pcol[p]=pcol[np]; } else p++; }
    flip(bu,bv); tabu[bu][bv]=tabu[bv][bu]=it+tb+rnd()%tb;
    edge_count(1-c,bu,bv,MAXP,1);
    if(it%500==0){ printf("it=%ld pool=%d best=%ld lastdelta=%ld t=%.0fs\n",it,np,best,bd,(double)(clock()-t0)/CLOCKS_PER_SEC); fflush(stdout);}
  }
  printf("TIMEOUT it=%ld pool=%d best=%ld\n",it,np,best); return 1;
}
