// Simulated annealing for the 5-fiber problem behind Holden's reflection lift.
// Fibers f=0 (C), 1..4 (A_i) in F3^m. Constraints: each fiber a cap; 0 notin C+A_i+A_i; 0 notin A_i+A_j+A_k (i,j,k distinct).
// Lifted cap size = 8*(|C|+sum|A_i|) in F3^(m+4).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
static int m,N; static unsigned short *ADD; static unsigned short *NEG;
static unsigned char in[5][6561]; static int mem[5][6561], pos[5][6561], cnt[5];
static unsigned long long rs=88172645463325252ULL; static inline unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static inline double ur(){return (xr()>>11)*(1.0/9007199254740992.0);}
static inline int third(int x,int y){return NEG[ADD[x*N+y]];}
static int pairs_g[5][8],pairs_h[5][8],np[5];
static void setup_pairs(){ for(int f=0;f<5;f++){np[f]=0;}
  // f=0: (0,0),(i,i)
  pairs_g[0][np[0]]=0;pairs_h[0][np[0]++]=0; for(int i=1;i<=4;i++){pairs_g[0][np[0]]=i;pairs_h[0][np[0]++]=i;}
  for(int i=1;i<=4;i++){ pairs_g[i][np[i]]=i;pairs_h[i][np[i]++]=i; pairs_g[i][np[i]]=0;pairs_h[i][np[i]++]=i;
    for(int j=1;j<=4;j++)for(int k=j+1;k<=4;k++) if(j!=i&&k!=i){pairs_g[i][np[i]]=j;pairs_h[i][np[i]++]=k;} } }
static int count(int f,int x){ int c=0;
  for(int p=0;p<np[f];p++){int g=pairs_g[f][p],h=pairs_h[f][p];
    for(int t=0;t<cnt[g];t++){int y=mem[g][t]; if(g==f&&y==x) continue; int z=third(x,y);
      if(!in[h][z]) continue; if(h==f&&z==x) continue; if(g==h && y>z) continue; c++; } }
  if(f>0 && in[0][x]) c++;
  return c; }
static void add(int f,int x){in[f][x]=1;pos[f][x]=cnt[f];mem[f][cnt[f]++]=x;}
static void rem(int f,int x){in[f][x]=0;int p=pos[f][x];int l=mem[f][--cnt[f]];mem[f][p]=l;pos[f][l]=p;}
int main(int argc,char**argv){ m=atoi(argv[1]); long long iters=atoll(argv[2]); double T0=atof(argv[3]),T1=atof(argv[4]); double lam=atof(argv[5]); rs^=(unsigned long long)atoll(argv[6])*2654435761ULL; const char*out=argv[7];
  int restricted = argc>8 ? atoi(argv[8]) : 0; // 1: A3=A4=empty etc not used
  N=1;for(int i=0;i<m;i++)N*=3; ADD=malloc(sizeof(short)*N*N); NEG=malloc(sizeof(short)*N);
  for(int x=0;x<N;x++){int a=x,nb=0,p=1;for(int i=0;i<m;i++){int d=a%3;a/=3;nb+=((3-d)%3)*p;p*=3;}NEG[x]=nb;
    for(int y=0;y<N;y++){int a1=x,b1=y,s=0;p=1;for(int i=0;i<m;i++){s+=((a1%3+b1%3)%3)*p;a1/=3;b1/=3;p*=3;}ADD[x*N+y]=s;}}
  setup_pairs(); long long V=0; int size=0,best=0; time_t st=time(0);
  for(long long it=0;it<iters;it++){ double T=T0*pow(T1/T0,(double)it/iters);
    int f=xr()%5,x=xr()%N; int c=count(f,x);
    if(in[f][x]){ double d=-1+lam*c; if(d>=0||ur()<exp(d/T)){rem(f,x);V-=c;size--;} }
    else { double d=1-lam*c; if(d>=0||ur()<exp(d/T)){add(f,x);V+=c;size++;} }
    if(V==0&&size>best){best=size; FILE*fo=fopen(out,"w"); fprintf(fo,"%d %d\n",m,best); for(int g=0;g<5;g++){for(int t=0;t<cnt[g];t++)fprintf(fo,"%d %d\n",g,mem[g][t]);} fclose(fo);
      fprintf(stderr,"it=%lld best=%d (lift %d) sizes %d %d %d %d %d t=%lds\n",it,best,8*best,cnt[0],cnt[1],cnt[2],cnt[3],cnt[4],(long)(time(0)-st)); }
  }
  printf("final best=%d lift=%d\n",best,8*best); return 0; }
