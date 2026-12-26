// [HP] Iterated local search for the 5-fiber reflection-lift problem (see lift_sa.c header). Incremental conflict counts.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define MAXN 6561
static int m,N; static unsigned short *ADD,*NEG;
static unsigned char in[5][MAXN]; static int conf[5][MAXN]; static int memf[5*MAXN],memx[5*MAXN],pos[5][MAXN],sz;
static unsigned long long rs=88172645463325252ULL; static inline unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static int hopt[5][5][2],nh[5][5];
static void setup(){ for(int f=0;f<5;f++)for(int g=0;g<5;g++){nh[f][g]=0;
  if(f==0&&g==0){hopt[f][g][nh[f][g]++]=0;}
  else if(f==g){hopt[f][g][nh[f][g]++]=f;hopt[f][g][nh[f][g]++]=0;}
  else if(f==0||g==0){hopt[f][g][nh[f][g]++]=f+g;}
  else {for(int k=1;k<=4;k++) if(k!=f&&k!=g) hopt[f][g][nh[f][g]++]=k;} } }
static void upd(int f,int x,int d){ // u=(f,x) being added (d=+1) or removed (d=-1); u not counted as member during the loop
  if(f==0){for(int i=1;i<=4;i++)conf[i][x]+=d;} else conf[0][x]+=d;
  for(int t=0;t<sz;t++){int g=memf[t],y=memx[t]; int z=NEG[ADD[x*N+y]];
    for(int q=0;q<nh[f][g];q++){int h=hopt[f][g][q]; if((h==g&&z==y)||(h==f&&z==x)) continue; conf[h][z]+=d;} } }
static void add(int f,int x){upd(f,x,1); in[f][x]=1; pos[f][x]=sz; memf[sz]=f; memx[sz]=x; sz++;}
static void rem(int f,int x){in[f][x]=0; int p=pos[f][x]; sz--; memf[p]=memf[sz]; memx[p]=memx[sz]; pos[memf[p]][memx[p]]=p; upd(f,x,-1);}
static int cand[5*MAXN];
static int fill(){ int added=0; for(;;){ int nc=0; for(int f=0;f<5;f++)for(int x=0;x<N;x++) if(!in[f][x]&&conf[f][x]==0&&conf[f][NEG[x]]==0) cand[nc++]=f*N+x;
    if(!nc) break; int tries=0; while(nc&&tries<50){ tries++; int j=xr()%nc; int c=cand[j]; int f=c/N,x=c%N; add(f,x); int y=NEG[x];
      if(y==x){added++;break;} if(conf[f][y]==0){add(f,y);added+=2;break;} rem(f,x); cand[j]=cand[--nc]; }
    if(tries>=50||nc==0) break; } return added; }
static void save(const char*out){FILE*fo=fopen(out,"w"); fprintf(fo,"%d %d\n",m,sz); for(int t=0;t<sz;t++)fprintf(fo,"%d %d\n",memf[t],memx[t]); fclose(fo);}
int main(int argc,char**argv){ m=atoi(argv[1]); int secs=atoi(argv[2]); rs^=(unsigned long long)atoll(argv[3])*2654435761ULL; const char*out=argv[4]; const char*seed=(argc>5&&argv[5][0]!=0&&strcmp(argv[5],"-"))?argv[5]:0; int kmax=argc>6?atoi(argv[6]):6;
  N=1;for(int i=0;i<m;i++)N*=3; ADD=malloc(sizeof(short)*N*N); NEG=malloc(sizeof(short)*N);
  for(int x=0;x<N;x++){int a=x,nb=0,p=1;for(int i=0;i<m;i++){int d=a%3;a/=3;nb+=((3-d)%3)*p;p*=3;}NEG[x]=nb;}
  for(int x=0;x<N;x++)for(int y=0;y<N;y++){int a1=x,b1=y,s=0,p=1;for(int i=0;i<m;i++){s+=((a1%3+b1%3)%3)*p;a1/=3;b1/=3;p*=3;}ADD[x*N+y]=s;}
  setup();
  if(seed){FILE*fi=fopen(seed,"r"); int mm,n; if(fscanf(fi,"%d %d",&mm,&n)!=2) return 1; int g,x; while(fscanf(fi,"%d %d",&g,&x)==2){ if(conf[g][x]){fprintf(stderr,"seed infeasible at %d %d\n",g,x); return 2;} add(g,x);} fclose(fi);}
  fill(); int best=sz; save(out); time_t st=time(0); fprintf(stderr,"start %d\n",sz);
  static int bf[5*MAXN],bx[5*MAXN]; int bn=sz; memcpy(bf,memf,sizeof(int)*sz); memcpy(bx,memx,sizeof(int)*sz);
  long long it=0; while(time(0)-st<secs){ it++;
    int k=1+xr()%kmax; for(int j=0;j<k&&sz>0;j++){int t=xr()%sz; int f=memf[t],x=memx[t]; rem(f,x); if(in[f][NEG[x]]) rem(f,NEG[x]);} fill();
    if(sz>best){best=sz; save(out); fprintf(stderr,"it=%lld best=%d lift=%d t=%lds\n",it,best,8*best,(long)(time(0)-st));}
    if(sz>=bn){bn=sz; memcpy(bf,memf,sizeof(int)*sz); memcpy(bx,memx,sizeof(int)*sz);}
    else if(xr()%100>=3){ // revert to last accepted
      while(sz) rem(memf[sz-1],memx[sz-1]); for(int t=0;t<bn;t++) add(bf[t],bx[t]); }
    else {bn=sz; memcpy(bf,memf,sizeof(int)*sz); memcpy(bx,memx,sizeof(int)*sz);} }
  printf("final best=%d lift=%d iters=%lld\n",best,8*best,it); return 0; }
