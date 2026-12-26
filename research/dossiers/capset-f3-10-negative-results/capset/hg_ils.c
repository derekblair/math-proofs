// [HP] Weighted max independent set in a hypergraph (edges of size 2 or 3) by iterated local search. Generic.
// Input: "nv ne" then nv weights, then ne lines "k v1 .. vk". Output best set (vertex ids) to file.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
static int nv,ne,*w,*ek,*ev,*eoff,*vinc,*voff,*ecnt,*conf; static unsigned char*in; static int *mem,*pos,sz; long long tw;
static unsigned long long rs=88172645463325252ULL; static inline unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static void add(int u){ for(int t=voff[u];t<voff[u+1];t++){int e=vinc[t]; ecnt[e]++; if(ecnt[e]==ek[e]-1){for(int j=0;j<ek[e];j++){int x=ev[eoff[e]+j]; if(!in[x]&&x!=u) conf[x]++;}} else if(ecnt[e]==ek[e]) { /* full: should not happen */ } }
  // vertices for which u completes e-1: handled above; also u itself conf unchanged
  in[u]=1; pos[u]=sz; mem[sz++]=u; tw+=w[u]; }
static void rem(int u){ in[u]=0; int p=pos[u]; sz--; mem[p]=mem[sz]; pos[mem[p]]=p; tw-=w[u];
  for(int t=voff[u];t<voff[u+1];t++){int e=vinc[t]; if(ecnt[e]==ek[e]-1){for(int j=0;j<ek[e];j++){int x=ev[eoff[e]+j]; if(!in[x]&&x!=u) conf[x]--;}} ecnt[e]--; } }
static int *cand;
static void fill(){for(;;){int nc=0;for(int v=0;v<nv;v++) if(!in[v]&&conf[v]==0&&w[v]>0) cand[nc++]=v; if(!nc)break;
  // weighted pick: tournament of 2
  int a=cand[xr()%nc],b=cand[xr()%nc]; add(w[a]>=w[b]?a:b);} }
int main(int argc,char**argv){ FILE*f=fopen(argv[1],"r"); int secs=atoi(argv[2]); rs^=(unsigned long long)atoll(argv[3])*2654435761ULL; const char*out=argv[4]; int kmax=argc>5?atoi(argv[5]):6; const char*seed=argc>6?argv[6]:0;
  if(fscanf(f,"%d %d",&nv,&ne)!=2) return 1; w=malloc(sizeof(int)*nv); for(int i=0;i<nv;i++) if(fscanf(f,"%d",&w[i])!=1) return 1;
  ek=malloc(sizeof(int)*ne); eoff=malloc(sizeof(int)*(ne+1)); ev=malloc(sizeof(int)*3*(long)ne); int tot=0; int *deg=calloc(nv+1,sizeof(int));
  for(int e=0;e<ne;e++){ if(fscanf(f,"%d",&ek[e])!=1) return 1; eoff[e]=tot; for(int j=0;j<ek[e];j++){if(fscanf(f,"%d",&ev[tot])!=1) return 1; deg[ev[tot]]++; tot++;} } eoff[ne]=tot; fclose(f);
  voff=malloc(sizeof(int)*(nv+1)); voff[0]=0; for(int v=0;v<nv;v++) voff[v+1]=voff[v]+deg[v]; vinc=malloc(sizeof(int)*tot); int *fp=calloc(nv,sizeof(int));
  for(int e=0;e<ne;e++) for(int j=0;j<ek[e];j++){int v=ev[eoff[e]+j]; vinc[voff[v]+fp[v]++]=e;}
  ecnt=calloc(ne,sizeof(int)); conf=calloc(nv,sizeof(int)); in=calloc(nv,1); mem=malloc(sizeof(int)*nv); pos=malloc(sizeof(int)*nv); cand=malloc(sizeof(int)*nv);
  if(seed){FILE*g=fopen(seed,"r"); int v; while(fscanf(g,"%d",&v)==1){ if(!in[v]&&conf[v]==0) add(v);} fclose(g);}
  fill(); long long best=tw; int *bk=malloc(sizeof(int)*nv); int bn=sz; long long bw=tw; memcpy(bk,mem,sizeof(int)*sz);
  FILE*o=fopen(out,"w"); fprintf(o,"%lld\n",best); for(int t=0;t<sz;t++) fprintf(o,"%d\n",mem[t]); fclose(o); fprintf(stderr,"start %lld\n",best);
  time_t st=time(0); long long it=0;
  while(time(0)-st<secs){ it++; int k=1+xr()%kmax; for(int j=0;j<k&&sz;j++) rem(mem[xr()%sz]); fill();
    if(tw>best){best=tw; o=fopen(out,"w"); fprintf(o,"%lld\n",best); for(int t=0;t<sz;t++) fprintf(o,"%d\n",mem[t]); fclose(o); fprintf(stderr,"it=%lld best=%lld t=%lds\n",it,best,(long)(time(0)-st));}
    if(tw>=bw){bw=tw;bn=sz;memcpy(bk,mem,sizeof(int)*sz);} else if(xr()%100>=2){while(sz)rem(mem[sz-1]);for(int t=0;t<bn;t++)add(bk[t]);} else {bw=tw;bn=sz;memcpy(bk,mem,sizeof(int)*sz);} }
  printf("final best=%lld iters=%lld\n",best,it); return 0; }
