/* INDEP0AB close.c -- per-graph closure data for gate 0B (independent implementation).
   input lines: "n e m0 m1 ... m_{n-1}" (hex adjacency masks).  For each graph prints:
   n e conn delta maxdeg c8 longcyc(9..min(n,15)) sccut qh_noadm a_p7free s9edge a_sat
   SC-cut: exist disjoint A',B' (|.|>=2), tau(H[A'])>=2, tau(H[B'])>=2, and for all pairs a1!=a2 in A', b1!=b2 in B'
   there is j in 2..6 with a j-vertex path a1..a2 in H[A'] and an (8-j)-vertex path b1..b2 in H[B'].       */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 14
static int n, D=9; static uint16_t a[MAXN];
static uint16_t *dp;            /* dp[s*(1<<n)+mask] = ends */
static uint8_t *prof;           /* prof[(A*n+s)*n+e] bitmask of j-2 (j=2..8) */
typedef struct { uint64_t lo, hi; } S128;
static int in128(S128 s, int p){ return p<64 ? (s.lo>>p)&1 : (s.hi>>(p-64))&1; }
static void add128(S128 *s, int p){ if(p<64) s->lo|=1ull<<p; else s->hi|=1ull<<(p-64); }
static S128 good[128];
static int tau_ge2(uint16_t A){
  int e=0; for(int i=0;i<n;i++) if(A>>i&1) e+=__builtin_popcount(a[i]&A); if(e==0) return 0;
  for(int v=0;v<n;v++){ if(!(A>>v&1)) continue; /* does v cover all edges of H[A]? */
    uint16_t R=A&~(1u<<v); int er=0; for(int i=0;i<n;i++) if(R>>i&1) er+=__builtin_popcount(a[i]&R); if(er==0) return 0; }
  return 1;
}
int main(int argc,char**argv){
  if(argc>1) D=atoi(argv[1]);
  for(int p=0;p<128;p++){ good[p].lo=good[p].hi=0; for(int q=0;q<128;q++){ int ok=0; for(int j=2;j<=6;j++) if(((p>>(j-2))&1) && ((q>>(8-j-2))&1)) ok=1; if(ok) add128(&good[p],q);} }
  char line[512];
  while(fgets(line,sizeof line,stdin)){
    int e; char *pt=line; int off; if(sscanf(pt,"%d %d%n",&n,&e,&off)!=2) continue; pt+=off;
    for(int i=0;i<n;i++){ unsigned x; sscanf(pt,"%x%n",&x,&off); pt+=off; a[i]=(uint16_t)x; }
    int N=1<<n;
    dp=calloc((size_t)n*N,2);
    for(int s=0;s<n;s++){ uint16_t *d=dp+(size_t)s*N; d[1u<<s]=1u<<s;
      for(int mask=0;mask<N;mask++){ uint16_t en=d[mask]; if(!en) continue;
        for(int t=0;t<n;t++) if(en>>t&1){ uint16_t nb=a[t]&~mask; for(int u=0;u<n;u++) if(nb>>u&1) d[mask|1u<<u]|=1u<<u; } } }
    /* degrees, connectivity */
    int delta=99,maxd=0; for(int i=0;i<n;i++){ int d=__builtin_popcount(a[i]); if(d<delta)delta=d; if(d>maxd)maxd=d; }
    uint16_t seen=1, fr=1; while(fr){ uint16_t nf=0; for(int i=0;i<n;i++) if(fr>>i&1) nf|=a[i]; nf&=~seen; seen|=nf; fr=nf; }
    int conn = (seen==(uint16_t)(N-1));
    /* cycles */
    int c8=0, longc=0;
    for(int s=0;s<n;s++){ uint16_t *d=dp+(size_t)s*N;
      for(int mask=0;mask<N;mask++){ if(!(mask>>s&1)) continue; if((mask&((1u<<s)-1))) continue; int pc=__builtin_popcount(mask); if(pc<8) continue;
        if(d[mask]&a[s]){ if(pc==8) c8=1; else if(pc<=15) longc=1; } } }
    /* profiles */
    prof=calloc((size_t)N*n*n,1);
    for(int s=0;s<n;s++){ uint16_t *d=dp+(size_t)s*N;
      for(int mask=0;mask<N;mask++){ int pc=__builtin_popcount(mask); if(pc<2||pc>8||!(mask>>s&1)) continue; uint16_t en=d[mask]&~(1u<<s);
        for(int t=0;t<n;t++) if(en>>t&1) prof[((size_t)mask*n+s)*n+t]|=1u<<(pc-2); } }
    for(int b=0;b<n;b++) for(int A=0;A<N;A++) if(A>>b&1){ uint8_t *P=prof+(size_t)A*n*n, *Q=prof+(size_t)(A^(1<<b))*n*n; for(int k=0;k<n*n;k++) P[k]|=Q[k]; }
    /* SC-cut */
    S128 *ps=malloc(sizeof(S128)*N); uint8_t *okA=malloc(N);
    for(int A=0;A<N;A++){ okA[A]=0; ps[A].lo=ps[A].hi=0; if(__builtin_popcount(A)<2) continue; if(!tau_ge2(A)) continue;
      int bad=0; for(int i=0;i<n&&!bad;i++) if(A>>i&1) for(int j=i+1;j<n;j++) if(A>>j&1){ int p=prof[((size_t)A*n+i)*n+j]&0x7f; if(!(p&0x1f)) {bad=1;break;} add128(&ps[A],p); }
      if(!bad) okA[A]=1; }
    int sccut=0; int wA=0,wB=0;
    for(int A=1;A<N && !sccut;A++){ if(!okA[A]) continue; int comp=(N-1)&~A;
      for(int B=comp;B>0 && !sccut;B=(B-1)&comp){ if(B<A) continue; if(!okA[B]) continue;
        int ok=1; for(int p=0;p<128 && ok;p++) if(in128(ps[A],p)){ if((ps[B].lo&~good[p].lo)||(ps[B].hi&~good[p].hi)) ok=0; }
        if(ok){ sccut=1; wA=A; wB=B; } } }
    /* QH and Deg9 */
    uint16_t p7[MAXN], p6[MAXN]; int full=N-1;
    for(int i=0;i<n;i++){ p7[i]=p6[i]=0; for(int j=0;j<n;j++) if(j!=i){ int p=prof[((size_t)full*n+i)*n+j]; if(p>>(7-2)&1) p7[i]|=1u<<j; if(p>>(6-2)&1) p6[i]|=1u<<j; } }
    int amax=0; int nfree=0; uint16_t *fl=malloc(sizeof(uint16_t)*N);
    for(int S=0;S<N;S++){ int ok=1; for(int i=0;i<n;i++) if((S>>i&1) && (p7[i]&S)){ok=0;break;} if(ok){ fl[nfree++]=S; int pc=__builtin_popcount(S); if(pc>amax) amax=pc; } }
    int adm=0;
    for(int i=0;i<nfree && !adm;i++){ uint16_t S=fl[i]; uint16_t fb=0; for(int k=0;k<n;k++) if(S>>k&1) fb|=p6[k];
      for(int j=0;j<nfree;j++){ uint16_t T=fl[j]; if(T&fb) continue; uint16_t VC=S|T; int cov=1;
        for(int u=0;u<n&&cov;u++) if(!(VC>>u&1)) if(a[u]&~VC) cov=0;
        if(cov){ adm=1; break; } } }
    uint16_t S9=0; for(int i=0;i<n;i++) if(__builtin_popcount(a[i])==D) S9|=1u<<i;
    int s9edge=0; for(int i=0;i<n;i++) if((S9>>i&1) && (a[i]&S9)) s9edge=1;
    int asat=0; for(int i=0;i<nfree;i++) if(!(fl[i]&S9)){ int pc=__builtin_popcount(fl[i]); if(pc>asat) asat=pc; }
    printf("%d %d conn=%d delta=%d maxdeg=%d c8=%d longcyc=%d sccut=%d qh_adm=%d a=%d s9edge=%d asat=%d wA=%x wB=%x\n",n,e,conn,delta,maxd,c8,longc,sccut,adm,amax,s9edge,asat,wA,wB);
    fflush(stdout);
    free(dp); free(prof); free(ps); free(okA); free(fl);
  }
  return 0;
}
