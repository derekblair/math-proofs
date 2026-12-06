/* INDEP0AB genl.c -- independent enumerator (no nauty/geng/genc8d7, no reuse) of all graphs on n <= NMAX vertices
   that are C8-free, max degree <= D, and 7-set dense-free (every 7-subset spans <= 17 edges), with e >= t_n.
   Method: vertex addition of a minimum-degree vertex; t_{n-1} = ceil(t_n (n-2)/n) (complete: deleting a min-degree
   vertex of an n-graph with e >= t_n leaves e - floor(2e/n) >= t_{n-1}); dedup by own canonical form
   (equitable refinement + individualisation, twin pruning).  Output: one graph per line "n e m0 m1 ..." (hex masks). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 14
typedef unsigned __int128 u128;
static int D = 9, NMAX = 11, TTOP = 25;
typedef struct { int n; uint16_t a[MAXN]; } G;
/* ---------------- canonical form ---------------- */
static int cn; static uint16_t ca[MAXN];
static u128 best; static long leaves; static int bestset;
static u128 code_of(int *lab){ /* lab[pos] = vertex */
  int inv[MAXN]; for(int i=0;i<cn;i++) inv[lab[i]]=i;
  u128 c=0; int k=0;
  for(int i=0;i<cn;i++) for(int j=i+1;j<cn;j++){ if(ca[lab[i]]>>lab[j]&1) c|=((u128)1)<<k; k++; }
  (void)inv; return c;
}
/* partition: cell index per position; represented as array of vertices and cell starts */
static void refine(int *lab, int *cellstart, int *ncell){
  /* cellstart[c] for c<*ncell, cells contiguous in lab */
  int changed=1;
  while(changed){
    changed=0;
    int cellof[MAXN];
    for(int c=0;c<*ncell;c++){ int e = (c+1<*ncell)?cellstart[c+1]:cn; for(int p=cellstart[c];p<e;p++) cellof[lab[p]]=c; }
    int newlab[MAXN], newstart[MAXN+1], nn=0, nl=0;
    for(int c=0;c<*ncell;c++){
      int s=cellstart[c], e=(c+1<*ncell)?cellstart[c+1]:cn;
      if(e-s==1){ newstart[nn++]=nl; newlab[nl++]=lab[s]; continue; }
      /* signature: counts of neighbours in each cell */
      int sig[MAXN][MAXN]; int vs[MAXN]; int k=e-s;
      for(int i=0;i<k;i++){ int v=lab[s+i]; vs[i]=v; for(int d=0;d<*ncell;d++) sig[i][d]=0;
        for(int u=0;u<cn;u++) if(ca[v]>>u&1) sig[i][cellof[u]]++; }
      /* sort indices by signature (insertion sort, stable) */
      int idx[MAXN]; for(int i=0;i<k;i++) idx[i]=i;
      for(int i=1;i<k;i++){ int t=idx[i], j=i-1;
        while(j>=0 && memcmp(sig[idx[j]],sig[t],sizeof(int)* *ncell)>0){ idx[j+1]=idx[j]; j--; } idx[j+1]=t; }
      for(int i=0;i<k;i++){
        if(i==0 || memcmp(sig[idx[i]],sig[idx[i-1]],sizeof(int)* *ncell)!=0){ newstart[nn++]=nl; if(i>0) changed=1; }
        newlab[nl++]=vs[idx[i]];
      }
    }
    memcpy(lab,newlab,sizeof(int)*cn); memcpy(cellstart,newstart,sizeof(int)*nn); *ncell=nn;
  }
}
static void search(int *lab, int *cellstart, int ncell){
  refine(lab,cellstart,&ncell);
  if(ncell==cn){ leaves++; u128 c=code_of(lab); if(!bestset||c<best){best=c;bestset=1;} return; }
  if(leaves>20000000){ fprintf(stderr,"LEAF CAP EXCEEDED\n"); exit(3); }
  int tc=-1; for(int c=0;c<ncell;c++){ int e=(c+1<ncell)?cellstart[c+1]:cn; if(e-cellstart[c]>1){ tc=c; break; } }
  int s=cellstart[tc], e=(tc+1<ncell)?cellstart[tc+1]:cn;
  int tried[MAXN]; int nt=0;
  for(int i=s;i<e;i++){
    int v=lab[i]; int skip=0;
    for(int t=0;t<nt;t++){ int w=tried[t]; uint16_t mv=ca[v]&~(1u<<w), mw=ca[w]&~(1u<<v); if(mv==mw){ skip=1; break; } }
    if(skip) continue; tried[nt++]=v;
    int lab2[MAXN], cs2[MAXN+1]; memcpy(lab2,lab,sizeof(int)*cn); memcpy(cs2,cellstart,sizeof(int)*ncell);
    /* move v to front of cell tc, split */
    for(int j=s;j<e;j++) if(lab2[j]==v){ lab2[j]=lab2[s]; lab2[s]=v; break; }
    int nc2=ncell+1; for(int c=ncell;c>tc+1;c--) cs2[c]=cs2[c-1]; cs2[tc+1]=s+1;
    search(lab2,cs2,nc2);
  }
}
static u128 canon(const G *g){
  cn=g->n; memcpy(ca,g->a,sizeof(uint16_t)*cn); bestset=0; leaves=0;
  int lab[MAXN], cs[MAXN+1]; for(int i=0;i<cn;i++) lab[i]=i; cs[0]=0;
  search(lab,cs,1); return best;
}
/* ---------------- properties ---------------- */
static int c8_through(const G *g, int v){ /* is there an 8-cycle through v? path of 8 vertices v=p0..p7 with p7~v */
  int stack_v[9]; uint16_t used=(uint16_t)(1u<<v);
  /* iterative DFS */
  int depth=0; stack_v[0]=v; int it[9]; it[0]=-1;
  while(depth>=0){
    int cur=stack_v[depth]; int u=it[depth]+1;
    for(; u<g->n; u++) if((g->a[cur]>>u&1) && !(used>>u&1)) break;
    if(u>=g->n){ used&=~(1u<<cur); if(depth==0) break; depth--; continue; }
    it[depth]=u;
    if(depth+1==7){ if(g->a[u]>>v&1) return 1; continue; }
    depth++; stack_v[depth]=u; it[depth]=-1; used|=1u<<u;
  }
  return 0;
}
static int dense_through(const G *g, int v){
  int n=g->n; /* all 7-subsets containing v */
  int others[MAXN], k=0; for(int i=0;i<n;i++) if(i!=v) others[k++]=i;
  if(n<7) return 0;
  int idx[6]; for(int i=0;i<6;i++) idx[i]=i;
  while(1){
    uint16_t S=1u<<v; for(int i=0;i<6;i++) S|=1u<<others[idx[i]];
    int e=0; for(int i=0;i<n;i++) if(S>>i&1) e+=__builtin_popcount(g->a[i]&S);
    if(e/2>17) return 1;
    int i=5; while(i>=0 && idx[i]==k-6+i) i--; if(i<0) break; idx[i]++; for(int j=i+1;j<6;j++) idx[j]=idx[j-1]+1;
  }
  return 0;
}
static int ecount(const G *g){ int e=0; for(int i=0;i<g->n;i++) e+=__builtin_popcount(g->a[i]); return e/2; }
/* ---------------- hash set ---------------- */
typedef struct { u128 *k; G *g; long cap, cnt; } HS;
static void hs_init(HS *h, long cap){ h->cap=cap; h->cnt=0; h->k=calloc(cap,sizeof(u128)); h->g=malloc(sizeof(G)*cap); }
static int hs_add(HS *h, u128 key, const G *g){
  u128 kk=key+1; uint64_t lo=(uint64_t)kk ^ (uint64_t)(kk>>64)*0xC2B2AE3D27D4EB4Full; long i=(long)(((lo*0x9E3779B97F4A7C15ull)>>20)%(uint64_t)h->cap);
  while(h->k[i]){ if(h->k[i]==kk) return 0; i=(i+1)%h->cap; }
  h->k[i]=kk; h->g[i]=*g; h->cnt++; if(h->cnt*2>h->cap){ fprintf(stderr,"hash full\n"); exit(4);} return 1;
}
static G canon_graph(const G *g){ /* relabel by canonical code (recompute from code) */
  u128 c=canon(g); G r; r.n=g->n; memset(r.a,0,sizeof(r.a)); int k=0;
  for(int i=0;i<r.n;i++) for(int j=i+1;j<r.n;j++){ if((c>>k)&1){ r.a[i]|=1u<<j; r.a[j]|=1u<<i; } k++; }
  return r;
}
int main(int argc, char **argv){
  if(argc>1) D=atoi(argv[1]); if(argc>2) NMAX=atoi(argv[2]); if(argc>3) TTOP=atoi(argv[3]);
  const char *outp = argc>4?argv[4]:"genl.out";
  int t[MAXN+1]; t[NMAX]=TTOP; for(int n=NMAX;n>=2;n--){ int num=t[n]*(n-2); t[n-1]=(num+n-1)/n; if(t[n-1]<0)t[n-1]=0; }
  t[1]=0;
  FILE *fo=fopen(outp,"w");
  G *cur=malloc(sizeof(G)); int ncur=1; cur[0].n=1; cur[0].a[0]=0;
  for(int n=2;n<=NMAX;n++){
    HS h; hs_init(&h, 1<<22);
    long cand=0;
    for(int r=0;r<ncur;r++){
      G *R=&cur[r]; int er=ecount(R); int m=n-1;
      int degR[MAXN]; int mindeg=99; for(int i=0;i<m;i++){ degR[i]=__builtin_popcount(R->a[i]); }
      (void)mindeg;
      for(uint32_t N=0; N<(1u<<m); N++){
        int d=__builtin_popcount(N);
        if(er+d<t[n]) continue; if(d>D) continue;
        int ok=1;
        for(int i=0;i<m;i++){ int dn=degR[i]+((N>>i)&1); if(dn>D || dn<d){ ok=0; break; } }
        if(!ok) continue;
        G g=*R; g.n=n; g.a[m]=(uint16_t)N; for(int i=0;i<m;i++) if(N>>i&1) g.a[i]|=1u<<m;
        cand++;
        if(c8_through(&g,m)) continue;
        if(dense_through(&g,m)) continue;
        G cg=canon_graph(&g);
        u128 key=canon(&cg);
        hs_add(&h,key,&cg);
      }
    }
    free(cur); cur=malloc(sizeof(G)*(h.cnt+1)); ncur=0;
    for(long i=0;i<h.cap;i++) if(h.k[i]) cur[ncur++]=h.g[i];
    int hist[80]={0}; for(int i=0;i<ncur;i++) hist[ecount(&cur[i])]++;
    fprintf(stderr,"n=%d t=%d candidates=%ld classes=%d  by e:",n,t[n],cand,ncur);
    for(int e=0;e<80;e++) if(hist[e]) fprintf(stderr," %d:%d",e,hist[e]); fprintf(stderr,"\n");
    for(int i=0;i<ncur;i++){ fprintf(fo,"%d %d",cur[i].n,ecount(&cur[i])); for(int j=0;j<n;j++) fprintf(fo," %x",cur[i].a[j]); fprintf(fo,"\n"); }
    free(h.k); free(h.g);
  }
  fclose(fo); return 0;
}
