// Big34_9 prototype 2 (native, Neon review pending): individualize vertex 0 = a max-degree vertex (N(0) = 1..d0),
// optionally vertex 1 = a max-degree vertex of N(0); cells sorted by degree. Up-closed QH leaves.
// usage: gs9b E AMAX LEVEL
#include <stdio.h>
#include <stdlib.h>
#define N 9
int E,AMAX,LEVEL,MASKB,NODENSE,EB; unsigned adj[N];
long nforb,nforbd,nfsum,nfmax,nodes,surv,lc[6],ldeg,lqh;
int np; int pa[64],pb[64]; char st[64];
int ge[N][N]; // ge[i][j]=1: constraint d(i) >= d(j)
static int c8path(int x,int target,unsigned used,int len){
  for(int y=0;y<N;y++) if((adj[x]>>y&1)&&!(used>>y&1)){
    if(y==target){ if(len+1==8) return 1; else continue; }
    if(len+1<8 && c8path(y,target,used|1u<<y,len+1)) return 1; }
  return 0; }
static int dense(int u,int v){
  for(int a=0;a<N;a++) for(int b=a+1;b<N;b++){ if(a==u||a==v||b==u||b==v) continue;
    unsigned W=((1u<<N)-1)&~(1u<<a)&~(1u<<b); int m=0; for(int i=0;i<N;i++) if(W>>i&1) m+=__builtin_popcount(adj[i]&W);
    if(m/2+1>=18) return 1; }
  return 0; }
static unsigned P7[N],P6[N];
static void paths(int s,int x,unsigned used,int len){
  if(len==6) P6[s]|=1u<<x; if(len==7){ P7[s]|=1u<<x; return; }
  for(int y=0;y<N;y++) if((adj[x]>>y&1)&&!(used>>y&1)) paths(s,y,used|1u<<y,len+1); }
static int freeS[512],nf; long pairc,dfsn;
static unsigned AJ[N];
static void dfs(int v,unsigned S,unsigned T,unsigned R){ dfsn++; if(v==N) return;
  for(int c=0;c<4;c++){ unsigned b=1u<<v; unsigned S2=S,T2=T,R2=R;
    if(c==0){ if(AJ[v]&R) continue; R2|=b; }
    if(c==1||c==3){ if(P7[v]&S) continue; if(P6[v]&T) continue; S2|=b; }
    if(c==2||c==3){ if(P7[v]&T) continue; if(P6[v]&S) continue; T2|=b; }
    if(c==3 && 0) continue;
    dfs(v+1,S2,T2,R2); } }

static int qhclosed(void){
  for(int s=0;s<N;s++){P7[s]=P6[s]=0;} for(int s=0;s<N;s++) paths(s,s,1u<<s,1);
  nf=0; int A=0;
  for(unsigned S=0;S<512;S++){ int ok=1; for(int v=0;v<N&&ok;v++) if((S>>v&1)&&(P7[v]&S)) ok=0;
    if(ok){ freeS[nf++]=S; int c=__builtin_popcount(S); if(c>A)A=c; } }
  if(A>AMAX) return 0; if(3*A+EB>46) return 0; nfsum+=nf; if(nf>nfmax)nfmax=nf;
  for(int i=0;i<nf;i++){ unsigned S=freeS[i],ps=0; for(int v=0;v<N;v++) if(S>>v&1) ps|=P6[v];
    for(int j=0;j<nf;j++){ unsigned T=freeS[j]; if(T&ps) continue; unsigned R=((1u<<N)-1)&~(S|T); int ind=1;
      for(int v=0;v<N&&ind;v++) if((R>>v&1)&&(adj[v]&R)) ind=0;
      if(ind) return 0; } }
  return 1; }
static const int U2[10]={0,0,1,3,6,10,15,17,20,23};
static int bounds(void){ // 0 ok, else leaf type
  int cur[N]={0},und[N]={0},D[N];
  for(int i=0;i<np;i++){ if(st[i]=='i'){cur[pa[i]]++;cur[pb[i]]++;} else if(st[i]=='u'){und[pa[i]]++;und[pb[i]]++;} }
  for(int i=0;i<N;i++) D[i]=cur[i]+und[i];
  for(int i=0;i<N;i++) for(int j=0;j<N;j++) if(ge[i][j] && D[i]<cur[j]) return 5;
  for(int it=0;it<N;it++) for(int i=0;i<N;i++) for(int j=0;j<N;j++) if(ge[i][j]&&D[j]>D[i]) D[j]=D[i];
  int ne=0,nu=0; for(int i=0;i<np;i++){ if(st[i]=='i')ne++; else if(st[i]=='u')nu++; }
  if(ne+nu<E) return 1;
  int sum=0; for(int i=0;i<N;i++) sum+=D[i]; EB=ne+nu; if(sum/2<EB) EB=sum/2; if((MASKB&1) && sum/2<E) return 2;
  if(MASKB&2) for(int u=0;u<N;u++) for(int v=u+1;v<N;v++) if(17+D[u]+D[v]<E) return 4;
  // S = complement of a set X with |X| <= 3: e <= min(inc+und(S),U2|S|) + sum_{X} D
  if(MASKB&4) for(unsigned X=1;X<512;X++){ int k=__builtin_popcount(X); if(k>4) continue; int in=0;
    for(int i=0;i<np;i++) if(st[i]!='x' && !(X>>pa[i]&1) && !(X>>pb[i]&1)) in++;
    if(in>U2[N-k]) in=U2[N-k]; int t=in; for(int v=0;v<N;v++) if(X>>v&1) t+=D[v]; if(t<E) return 3; }
  return 0; }
static void rec(void){
  nodes++;
  int newx[64],nx=0;
  for(int i=0;i<np;i++) if(st[i]=='u'){ int a=pa[i],b=pb[i];
    if(c8path(b,a,1u<<b,1)){st[i]='x';newx[nx++]=i;nforb++;} else if(!NODENSE && dense(a,b)){st[i]='x';newx[nx++]=i;nforbd++;} }
  int b=bounds();
  if(b){ lc[b]++; goto out; }
  if(qhclosed()){ lqh++;
    for(int i=0;i<nf;i++){ unsigned S=freeS[i],ps=0; for(int v=0;v<N;v++) if(S>>v&1) ps|=P6[v]; unsigned al=511&~ps;
      for(int j=0;j<nf;j++) if((freeS[j]&~al)==0) pairc++; }
    for(int v=0;v<N;v++) AJ[v]=adj[v]; dfs(0,0,0,0);
    goto out; }
  { int i; for(i=0;i<np;i++) if(st[i]=='u') break;
    if(i==np){ surv++; printf("SURV"); for(int w=0;w<N;w++) printf(" %u",adj[w]); printf("\n"); }
    else { int a=pa[i],b=pb[i];
      st[i]='i'; adj[a]|=1u<<b; adj[b]|=1u<<a; rec();
      adj[a]&=~(1u<<b); adj[b]&=~(1u<<a); st[i]='x'; rec(); st[i]='u'; } }
out:
  for(int j=0;j<nx;j++) st[newx[j]]='u'; }
static int cellof[N];
static void setup_ge(void){ for(int i=0;i<N;i++) for(int j=0;j<N;j++) ge[i][j]=0;
  for(int j=1;j<N;j++) ge[0][j]=1;
  for(int i=0;i<N;i++) for(int j=i+1;j<N;j++) if(cellof[i]==cellof[j]) ge[i][j]=1; }
static int idx(int a,int b){ for(int i=0;i<np;i++) if(pa[i]==a&&pb[i]==b) return i; return -1; }
static void fix(int a,int b,int inc){ int i=idx(a<b?a:b,a<b?b:a); st[i]=inc?'i':'x'; if(inc){adj[a]|=1u<<b;adj[b]|=1u<<a;} }
static void reset(void){ np=0; for(int b=1;b<N;b++) for(int a=0;a<b;a++){pa[np]=a;pb[np]=b;st[np]='u';np++;} for(int w=0;w<N;w++) adj[w]=0; }
int main(int argc,char**argv){
  E=atoi(argv[1]); AMAX=atoi(argv[2]); LEVEL=atoi(argv[3]); MASKB=getenv("MASKB")?atoi(getenv("MASKB")):7; NODENSE=getenv("NODENSE")!=NULL; long tot=0;
  for(int d0=5;d0<=8;d0++){
    if(LEVEL==1){ reset(); for(int j=1;j<N;j++) fix(0,j,j<=d0);
      for(int i=0;i<N;i++) cellof[i]= i==0?0 : i<=d0?1:2; setup_ge();
      long n0=nodes; rec(); printf("ROOT d0=%d nodes %ld\n",d0,nodes-n0); fflush(stdout); }
    else for(int k1=0;k1<=d0-1;k1++) for(int k2=0;k2<=8-d0;k2++){ if(1+k1+k2>d0) continue;
      reset(); for(int j=1;j<N;j++) fix(0,j,j<=d0);
      for(int j=2;j<N;j++) fix(1,j, (j<=1+k1) || (j>d0 && j<=d0+k2));
      for(int i=0;i<N;i++) cellof[i]= i==0?0 : i==1?1 : i<=1+k1?2 : i<=d0?3 : i<=d0+k2?4:5; setup_ge();
      for(int j=2;j<=d0;j++) ge[1][j]=1;
      long n0=nodes; rec(); printf("ROOT d0=%d k1=%d k2=%d nodes %ld\n",d0,k1,k2,nodes-n0); fflush(stdout); }
  }
  printf("pairc/leaf %.0f dfs/leaf %.0f\n",(double)pairc/lqh,(double)dfsn/lqh); printf("FORB %ld FORBD %ld nfavg %.1f nfmax %ld\n",nforb,nforbd,lqh?(double)nfsum/lqh:0.0,nfmax); printf("TOTAL nodes %ld surv %ld cnt %ld sum %ld setb %ld dense %ld deg %ld qh %ld\n",nodes,surv,lc[1],lc[2],lc[3],lc[4],lc[5],lqh);
}
