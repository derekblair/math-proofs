// Big34_9 certificate emitter (native, Neon review pending). Same search as gs9b (LEVEL 2, no dense forbids, sum+deg
// bounds), QH leaf: A(I) <= 7, 6A + sum D' <= 92, no admissible pair. Writes one tree per root to stdout:
// "ROOT d0 k1 k2" then prefix lines: "F c0..c7" (forbid c0c1, C8 witness), "S a b" (split; include subtree first),
// "Lsum", "Ldeg i j", "Lqh A" (A = max free-set size), "Lsurv a0..a8" (adjacency masks), "END".
#include <stdio.h>
#include <stdlib.h>
#define N 9
unsigned adj[N]; int np; int pa[64],pb[64]; char st[64]; int ge[N][N];
long nodes;
static int pathv[16];
static int c8path(int x,int target,unsigned used,int len){
  for(int y=0;y<N;y++) if((adj[x]>>y&1)&&!(used>>y&1)){
    if(y==target){ if(len+1==8){ return 1;} else continue; }
    if(len+1<8){ pathv[len]=y; if(c8path(y,target,used|1u<<y,len+1)) return 1; } }
  return 0; }
static unsigned P7[N],P6[N];
static void paths(int s,int x,unsigned used,int len){
  if(len==6) P6[s]|=1u<<x; if(len==7){ P7[s]|=1u<<x; return; }
  for(int y=0;y<N;y++) if((adj[x]>>y&1)&&!(used>>y&1)) paths(s,y,used|1u<<y,len+1); }
static int freeS[512],nf,Amax;
static int qhclosed(int sumDp){
  for(int s=0;s<N;s++){P7[s]=P6[s]=0;} for(int s=0;s<N;s++) paths(s,s,1u<<s,1);
  nf=0; int A=0;
  for(unsigned S=0;S<512;S++){ int ok=1; for(int v=0;v<N&&ok;v++) if((S>>v&1)&&(P7[v]&S)) ok=0;
    if(ok){ freeS[nf++]=S; int c=__builtin_popcount(S); if(c>A)A=c; } }
  if(A>7) return 0; if(6*A+sumDp>92) return 0;
  for(int i=0;i<nf;i++){ unsigned S=freeS[i],ps=0; for(int v=0;v<N;v++) if(S>>v&1) ps|=P6[v];
    for(int j=0;j<nf;j++){ unsigned T=freeS[j]; if(T&ps) continue; unsigned R=((1u<<N)-1)&~(S|T); int ind=1;
      for(int v=0;v<N&&ind;v++) if((R>>v&1)&&(adj[v]&R)) ind=0;
      if(ind) return 0; } }
  Amax=A; return 1; }
static int li,lj;
static int bounds(int *sumDp){
  int cur[N]={0},und[N]={0},D[N];
  for(int i=0;i<np;i++){ if(st[i]=='i'){cur[pa[i]]++;cur[pb[i]]++;} else if(st[i]=='u'){und[pa[i]]++;und[pb[i]]++;} }
  for(int i=0;i<N;i++) D[i]=cur[i]+und[i];
  for(int i=0;i<N;i++) for(int j=0;j<N;j++) if(ge[i][j] && D[i]<cur[j]){ li=i; lj=j; return 5; }
  for(int it=0;it<N;it++) for(int i=0;i<N;i++) for(int j=0;j<N;j++) if(ge[i][j]&&D[j]>D[i]) D[j]=D[i];
  int sum=0; for(int i=0;i<N;i++) sum+=D[i]; *sumDp=sum; if(sum<40) return 2;
  return 0; }
static void rec(void){
  nodes++;
  int newx[64],nx=0;
  for(int i=0;i<np;i++) if(st[i]=='u'){ int a=pa[i],b=pb[i];
    if(c8path(b,a,1u<<b,1)){ st[i]='x';newx[nx++]=i;
      printf("F %d %d",a,b); for(int k=1;k<7;k++) printf(" %d",pathv[k]); printf("\n"); } }
  int sd; int b=bounds(&sd);
  if(b==5){ printf("Ldeg %d %d\n",li,lj); goto out; }
  if(b==2){ printf("Lsum\n"); goto out; }
  if(qhclosed(sd)){ printf("Lqh %d\n",Amax); goto out; }
  { int i; for(i=0;i<np;i++) if(st[i]=='u') break;
    if(i==np){ printf("Lsurv"); for(int w=0;w<N;w++) printf(" %u",adj[w]); printf("\n"); }
    else { int a=pa[i],b=pb[i]; printf("S %d %d\n",a,b);
      st[i]='i'; adj[a]|=1u<<b; adj[b]|=1u<<a; rec();
      adj[a]&=~(1u<<b); adj[b]&=~(1u<<a); st[i]='x'; rec(); st[i]='u'; } }
out:
  for(int j=0;j<nx;j++) st[newx[j]]='u'; }
static int cellof[N];
static int idx(int a,int b){ for(int i=0;i<np;i++) if(pa[i]==a&&pb[i]==b) return i; return -1; }
static void fix(int a,int b,int inc){ int i=idx(a<b?a:b,a<b?b:a); st[i]=inc?'i':'x'; if(inc){adj[a]|=1u<<b;adj[b]|=1u<<a;} }
static void reset(void){ np=0; for(int b=1;b<N;b++) for(int a=0;a<b;a++){pa[np]=a;pb[np]=b;st[np]='u';np++;} for(int w=0;w<N;w++) adj[w]=0; }
int main(void){
  for(int d0=1;d0<=8;d0++) for(int k1=0;k1<=d0-1;k1++) for(int k2=0;k2<=8-d0;k2++){
    reset(); for(int j=1;j<N;j++) fix(0,j,j<=d0);
    for(int j=2;j<N;j++) fix(1,j, (j<=1+k1) || (j>d0 && j<=d0+k2));
    for(int i=0;i<N;i++) cellof[i]= i==0?0 : i==1?1 : i<=1+k1?2 : i<=d0?3 : i<=d0+k2?4:5;
    for(int i=0;i<N;i++) for(int j=0;j<N;j++) ge[i][j]=0;
    for(int j=1;j<N;j++) ge[0][j]=1;
    for(int i=0;i<N;i++) for(int j=i+1;j<N;j++) if(cellof[i]==cellof[j]) ge[i][j]=1;
    for(int j=2;j<=d0;j++) ge[1][j]=1;
    printf("ROOT %d %d %d\n",d0,k1,k2); rec(); printf("END\n"); }
  fprintf(stderr,"nodes %ld\n",nodes);
}
