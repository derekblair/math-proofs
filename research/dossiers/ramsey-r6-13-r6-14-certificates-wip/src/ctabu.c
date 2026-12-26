// [HP] circulant (s,t) tabu search over distance sets on Z_n.
// usage: ctabu n s t secs seed outprefix [seedfile: distances list] [cap] [budget] [nsample]
// cost = W_RED*#red K_s through 0 + #blue K_t through 0 (each capped; node budget per count).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#define W 8
typedef struct{uint64_t w[W];} bs;
static int n,S,T,H; static unsigned char dist[260];
static bs Gr[512],Gb[512];
static unsigned long long rs=88172645463325252ULL; static inline unsigned long long rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static inline int pc(const bs*a){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(a->w[i]);return c;}
static inline int empty(const bs*a){for(int i=0;i<W;i++)if(a->w[i])return 0;return 1;}
static inline void setb(bs*a,int v){a->w[v>>6]|=1ULL<<(v&63);} static inline void clr(bs*a,int v){a->w[v>>6]&=~(1ULL<<(v&63));}
static bs*G; static long cnt,cap=200,nodes,budget=300000;
static void rec(bs P,int k){
  if(cnt>=cap) return; if(++nodes>budget){cnt=cap;return;}
  int order[512],col[512],m=0; bs U=P; int c=0;
  while(!empty(&U)){c++; bs Q=U; while(!empty(&Q)){int i=0;while(!Q.w[i])i++; int v=i*64+__builtin_ctzll(Q.w[i]);
      clr(&Q,v); clr(&U,v); for(int j=0;j<W;j++) Q.w[j]&=~G[v].w[j]; order[m]=v; col[m]=c; m++;}}
  for(int idx=m-1;idx>=0;idx--){ if(col[idx]<k) return; int v=order[idx];
    if(k==1){cnt++; if(cnt>=cap) return; clr(&P,v); continue;}
    bs NP; for(int j=0;j<W;j++) NP.w[j]=P.w[j]&G[v].w[j]; clr(&P,v);
    rec(NP,k-1); if(cnt>=cap) return; }
}
static void build(){ // full circulant adjacency
  for(int i=0;i<n;i++){memset(&Gr[i],0,sizeof(bs));memset(&Gb[i],0,sizeof(bs));}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++) if(i!=j){int d=(j-i+n)%n; if(d>n-d)d=n-d; if(dist[d]) setb(&Gr[i],j); else setb(&Gb[i],j);} }
static long capb; static long countc(int red){ G=red?Gr:Gb; bs P=G[0]; cnt=0; nodes=0; long sc=cap; if(red) cap=1000000; rec(P,(red?S:T)-1); cap=sc; return cnt; }
static long cost(long*cr,long*cb){ build(); *cr=countc(1); *cb=countc(0); return 20*(*cr)+(*cb); }
int main(int argc,char**argv){
  n=atoi(argv[1]); S=atoi(argv[2]); T=atoi(argv[3]); double secs=atof(argv[4]); rs^=atoll(argv[5])*0x9E3779B97F4A7C15ULL; const char*pre=argv[6];
  H=n/2; if(argc>8) cap=atol(argv[8]); if(argc>9) budget=atol(argv[9]); int ns=argc>10?atoi(argv[10]):H;
  memset(dist,0,sizeof dist);
  if(argc>7 && strcmp(argv[7],"-")){ FILE*f=fopen(argv[7],"r"); int d; while(fscanf(f,"%d",&d)==1) if(d>=1&&d<=H) dist[d]=1; fclose(f);}
  else for(int d=1;d<=H;d++) dist[d]=(rnd()%3==0);
  static long tabu[260]; long it=0; long cr,cb; long cur=cost(&cr,&cb), best=cur; clock_t t0=clock();
  printf("n=%d start cost=%ld (red %ld blue %ld)\n",n,cur,cr,cb); fflush(stdout);
  char bp[512];
  while((double)(clock()-t0)/CLOCKS_PER_SEC<secs){
    if(cur==0){ // exact confirm with unlimited budget/cap
      long sc=cap,sb=budget; cap=1; budget=1L<<62; long r=countc(1), b=countc(0); cap=sc; budget=sb;
      if(r==0&&b==0){ snprintf(bp,512,"%s_n%d_valid.txt",pre,n); FILE*g=fopen(bp,"w"); for(int d=1;d<=H;d++) if(dist[d]) fprintf(g,"%d ",d); fprintf(g,"\n"); fclose(g);
        printf("VALID n=%d it=%ld file=%s\n",n,it,bp); fflush(stdout); return 0; }
      cur=1; }
    it++; int bd=-1; long bc=1L<<60, bcr=0,bcb=0; int ties=0;
    for(int s=0;s<ns;s++){ int d = (ns>=H)? s+1 : 1+rnd()%H; dist[d]^=1; long a,b; long c=cost(&a,&b); dist[d]^=1;
      int tab = tabu[d]>it && c>=best; if(tab) continue;
      if(c<bc){bc=c;bd=d;bcr=a;bcb=b;ties=1;} else if(c==bc && rnd()%(++ties)==0){bd=d;bcr=a;bcb=b;} }
    if(bd<0) continue;
    dist[bd]^=1; cur=bc; tabu[bd]=it+5+rnd()%10;
    if(cur<best){best=cur; snprintf(bp,512,"%s_n%d_best.txt",pre,n); FILE*g=fopen(bp,"w"); for(int d=1;d<=H;d++) if(dist[d]) fprintf(g,"%d ",d); fprintf(g,"\n"); fclose(g);}
    printf("it=%ld cost=%ld (red %ld blue %ld) best=%ld t=%.0fs\n",it,cur,bcr,bcb,best,(double)(clock()-t0)/CLOCKS_PER_SEC); fflush(stdout);
  }
  printf("TIMEOUT best=%ld\n",best); return 1;
}
