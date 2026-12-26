// [HP] Iterated local search for large caps in PG(d,3) (d<=10), optional seed. A cap: no 3 collinear (projective lines have 4 points).
// Points: vectors in F3^(d+1), base-3 ints, normalised so the lowest-index nonzero digit is 1. AG(d+1,3) doubling: K u -K.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
static int d1,V,NP; static int *norm,*pid2vec; static unsigned char *in; static int *conf,*mem,*pos,sz;
static unsigned short ADD5[243][243],NEG5[243];
static unsigned long long rs=88172645463325252ULL; static inline unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static inline int vadd(int a,int b){int r=0,m=1;for(int k=0;k<3;k++){r+=ADD5[a%243][b%243]*m;a/=243;b/=243;m*=243;}return r;}
static inline int vneg(int a){int r=0,m=1;for(int k=0;k<3;k++){r+=NEG5[a%243]*m;a/=243;m*=243;}return r;}
static void upd(int p,int dl){int x=pid2vec[p]; for(int t=0;t<sz;t++){int y=pid2vec[mem[t]]; conf[norm[vadd(x,y)]]+=dl; conf[norm[vadd(x,vneg(y))]]+=dl;}}
static void add(int p){upd(p,1);in[p]=1;pos[p]=sz;mem[sz++]=p;}
static void rem(int p){in[p]=0;int q=pos[p];sz--;mem[q]=mem[sz];pos[mem[q]]=q;upd(p,-1);}
static int *cand;
static void fill(){for(;;){int nc=0;for(int p=0;p<NP;p++) if(!in[p]&&conf[p]==0) cand[nc++]=p; if(!nc)break; add(cand[xr()%nc]);}}
static void save(const char*o){FILE*f=fopen(o,"w");fprintf(f,"%d %d\n",d1,sz);for(int t=0;t<sz;t++){int x=pid2vec[mem[t]];for(int k=0;k<d1;k++){fprintf(f,"%d",x%3);x/=3;}fprintf(f,"\n");}fclose(f);}
int main(int argc,char**argv){ int d=atoi(argv[1]); d1=d+1; int secs=atoi(argv[2]); rs^=(unsigned long long)atoll(argv[3])*2654435761ULL; const char*out=argv[4]; const char*seed=(argc>5&&strcmp(argv[5],"-"))?argv[5]:0; int kmax=argc>6?atoi(argv[6]):6;
  for(int a=0;a<243;a++){int r=0,m=1,x=a;for(int k=0;k<5;k++){r+=((3-x%3)%3)*m;x/=3;m*=3;}NEG5[a]=r; for(int b=0;b<243;b++){int s=0,m2=1,x1=a,y1=b;for(int k=0;k<5;k++){s+=((x1%3+y1%3)%3)*m2;x1/=3;y1/=3;m2*=3;}ADD5[a][b]=s;}}
  V=1;for(int k=0;k<d1;k++)V*=3; norm=malloc(sizeof(int)*V); pid2vec=malloc(sizeof(int)*V); NP=0;
  for(int x=1;x<V;x++){int y=x; while(y%3==0) y/=3; if(y%3==1){norm[x]=NP;pid2vec[NP++]=x;}}
  for(int x=1;x<V;x++){int y=x; while(y%3==0) y/=3; if(y%3==2) norm[x]=norm[vneg(x)];}
  norm[0]=-1; in=calloc(NP,1); conf=calloc(NP,sizeof(int)); mem=malloc(sizeof(int)*NP); pos=malloc(sizeof(int)*NP); cand=malloc(sizeof(int)*NP);
  if(seed){FILE*f=fopen(seed,"r"); char buf[64]; int dd,n; if(fscanf(f,"%d %d",&dd,&n)!=2)return 1; while(fscanf(f,"%63s",buf)==1){int x=0,m=1;for(int k=0;k<d1;k++){x+=(buf[k]-'0')*m;m*=3;} int p=norm[x]; if(in[p]) continue; if(conf[p]) continue; add(p);} fclose(f); fprintf(stderr,"seed %d\n",sz);}
  fill(); int best=sz; save(out); fprintf(stderr,"start %d\n",sz); time_t st=time(0);
  int *bk=malloc(sizeof(int)*NP); int bn=sz; memcpy(bk,mem,sizeof(int)*sz); long long it=0;
  while(time(0)-st<secs){it++; int k=1+xr()%kmax; for(int j=0;j<k&&sz;j++) rem(mem[xr()%sz]); fill();
    if(sz>best){best=sz;save(out);fprintf(stderr,"it=%lld best=%d (AG(%d,3) doubling %d) t=%lds\n",it,best,d1,2*best,(long)(time(0)-st));}
    if(sz>=bn){bn=sz;memcpy(bk,mem,sizeof(int)*sz);} else if(xr()%100>=2){while(sz)rem(mem[sz-1]);for(int t=0;t<bn;t++)add(bk[t]);} else {bn=sz;memcpy(bk,mem,sizeof(int)*sz);} }
  printf("final best=%d doubling=%d iters=%lld\n",best,2*best,it); return 0; }
