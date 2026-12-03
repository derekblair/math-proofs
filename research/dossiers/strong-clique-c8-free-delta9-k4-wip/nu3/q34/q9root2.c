// (3,4) Q-completeness tree size probe (native, Neon review pending). Include/exclude over pairs of N vertices,
// leaves: cnt, deg, core (QH core monomorphic into included edges; A=6 cores only if E<=21), c8, disc, surv.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int N,E,NP; int pa[64],pb[64]; unsigned adj[16];
int NC; int cA[64],cn[64],ce[64],cu[64][32],cv[64][32]; unsigned cadj[64][16];
long nodes,lcnt,ldeg,lcore,lc8,ldisc,lsurv; long corehit[64];
FILE *sf;
static int mapv[16]; static unsigned used;
static int mono(int c,int i){
  if(i==cn[c]) return 1;
  for(int v=0;v<N;v++){ if(used>>v&1) continue;
    int ok=1; for(int j=0;j<i&&ok;j++) if((cadj[c][i]>>j&1) && !(adj[v]>>mapv[j]&1)) ok=0;
    if(!ok) continue; mapv[i]=v; used|=1u<<v; if(mono(c,i+1)){used&=~(1u<<v);return 1;} used&=~(1u<<v);}
  return 0;}
static int hascore(void){ for(int c=0;c<NC;c++){ if(cA[c]==6 && E>21) continue; used=0; if(mono(c,0)){corehit[c]++;return 1;} } return 0;}
static int cyc(int s,int x,unsigned seen,int len){ // 8-cycle through s with s minimal
  if(len==8) return adj[x]>>s&1;
  for(int y=s+1;y<N;y++) if((adj[x]>>y&1)&&!(seen>>y&1)) if(cyc(s,y,seen|1u<<y,len+1)) return 1;
  return 0;}
static int hasc8(void){ for(int s=0;s<N;s++) if(cyc(s,s,1u<<s,1)) return 1; return 0;}
static int conn(void){ unsigned r=1,o=0; while(r!=o){o=r; for(int v=0;v<N;v++) if(r>>v&1) r|=adj[v];} return r==(1u<<N)-1;}
int D0; static int cell(int i){ return i==0?0:(i<=D0?1:2); }
static int pth(int x,int b,unsigned seen,int len,int L){ if(len==L) return x==b; if(x==b) return 0;
  for(int y=0;y<N;y++) if((adj[x]>>y&1)&&!(seen>>y&1)) if(pth(y,b,seen|1u<<y,len+1,L)) return 1; return 0;}
static int forb(int a,int b){ return pth(a,b,1u<<a,1,8)||pth(a,b,1u<<a,1,7); }
long nforb;
static int degprune(int k){ int cur[16]={0},und[16]={0}; cur[0]=D0; for(int i=1;i<=D0;i++) cur[i]=1;
  for(int i=0;i<NP;i++){ if(i<k){ if(adj[pa[i]]>>pb[i]&1){cur[pa[i]]++;cur[pb[i]]++;} } else if(!forb(pa[i],pb[i])) {und[pa[i]]++;und[pb[i]]++;} else nforb++; }
  int sm=0; for(int i=0;i<N;i++){ int t=cur[i]+und[i]; sm+= t<D0?t:D0; } if(sm<2*E) return 1;
  for(int i=0;i<N;i++) if(cur[i]>D0) return 1;
  for(int i=1;i<N;i++) for(int j=i+1;j<N;j++) if(cell(i)==cell(j) && cur[i]+und[i]<cur[j]) return 1; return 0;}
static void dfs(int k,int ne,int lastInc){
  nodes++;
  if(ne>E || ne+(NP-k)<E){lcnt++;return;}
  if(degprune(k)){ldeg++;return;}
  if(lastInc){ if(hasc8()){lc8++;return;} if(hascore()){lcore++;return;} }
  if(k==NP){ if(!conn()){ldisc++;return;} lsurv++;
    for(int i=0;i<NP;i++) if(adj[pa[i]]>>pb[i]&1) fprintf(sf,"%d,%d ",pa[i],pb[i]); fprintf(sf,"\n"); return;}
  dfs(k+1,ne,0);
  adj[pa[k]]|=1u<<pb[k]; adj[pb[k]]|=1u<<pa[k];
  dfs(k+1,ne+1,1);
  adj[pa[k]]&=~(1u<<pb[k]); adj[pb[k]]&=~(1u<<pa[k]);
}
int main(int argc,char**argv){ N=atoi(argv[1]); E=atoi(argv[2]);
  D0=atoi(argv[3]); memset(adj,0,sizeof adj); for(int i=1;i<=D0;i++){adj[0]|=1u<<i; adj[i]|=1u;}
  NP=0; for(int b=N-1;b>=2;b--) for(int a=b-1;a>=1;a--){pa[NP]=a;pb[NP]=b;NP++;}
  FILE*f=fopen("cores.txt","r"); NC=0; int A,n,m;
  while(fscanf(f,"%d %d %d",&A,&n,&m)==3){ cA[NC]=A;cn[NC]=n;ce[NC]=m; memset(cadj[NC],0,sizeof cadj[NC]);
    for(int i=0;i<m;i++){int u,v; fscanf(f,"%d %d",&u,&v); cadj[NC][u]|=1u<<v; cadj[NC][v]|=1u<<u;} if(n<=N) NC++; }
  char fn[64]; sprintf(fn,"surv_%d_%d_%d.txt",N,E,D0); sf=fopen(fn,"w");
  dfs(0,D0,1);
  printf("D0=%d N=%d E=%d nodes=%ld leaves: cnt=%ld deg=%ld core=%ld c8=%ld disc=%ld surv=%ld\n",D0,N,E,nodes,lcnt,ldeg,lcore,lc8,ldisc,lsurv);
  for(int c=0;c<NC;c++) printf(" %ld",corehit[c]); printf("\n"); return 0;}
