// independent labelled checker for (4,3) residue jobs. Rules R1..R5 implemented from PROOF_K4D10 text.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef NU
#define NU 4
#endif
#define MAXQ 8
#define NL (1<<NU)
int DELTA=10; int nq, cqadj[MAXQ], cap[NU], mv[NU], uadj[NU];
unsigned char PO[NU][NU][10][10];
int pathJ[MAXQ][MAXQ]; // bitmask over j (number of vertices) of simple paths a..b in C[Q]
int degq[MAXQ];
int nedges, ea[64], eb[64];
unsigned int badmask[MAXQ][MAXQ][NL]; // R1: for (a,la) set of lb bad vs b  (a!=b)
unsigned char badself[MAXQ][NL];
long long LIMIT=2000000000LL;
int useR[6]={1,1,1,1,1,1};

static void dfs_paths(int start,int cur,int vis,int len){
  pathJ[start][cur]|=1<<len;
  for(int w=0;w<nq;w++) if(((cqadj[cur]>>w)&1)&&!((vis>>w)&1)) dfs_paths(start,w,vis|1<<w,len+1);
}
static int popc(int x){return __builtin_popcount(x);}

int lam[MAXQ];
long long survivors=0, nodes=0, r1leaves=0;
int ksum[NU];
int order[MAXQ];
int example_printed=0;
int sumavail;
int dbg=0;

int r1bad(int a,int b,int la,int lb){
  // exists j in pathJ[a][b], u in la, v in lb : PO[v][u][8-j][j]
  for(int j=1;j<=7;j++) if((pathJ[a][b]>>j)&1)
    for(int u=0;u<NU;u++) if((la>>u)&1)
      for(int v=0;v<NU;v++) if((lb>>v)&1)
        if(PO[v][u][8-j][j]) return 1;
  return 0;
}

// full check of R2..R5 for complete labelling; returns 1 if labelling survives
int check_full(int *why){
  int avail=0;
  for(int b=0;b<nq;b++) avail+=DELTA-popc(lam[b])-degq[b];
  // R4
  for(int b=0;b<nq;b++) if(popc(lam[b])+degq[b]>DELTA){*why=4;return 0;}
  int k[NU]={0};
  for(int b=0;b<nq;b++) for(int u=0;u<NU;u++) if((lam[b]>>u)&1) k[u]++;
  for(int u=0;u<NU;u++) if(k[u]>cap[u]){*why=4;return 0;}
  int w[NU]; for(int u=0;u<NU;u++) w[u]=mv[u]-k[u];
  // minimal admissible sets per u
  static int A[NU][300]; int nA[NU];
  int minsz[NU];
  for(int u=0;u<NU;u++){
    nA[u]=0; minsz[u]=99;
    if(w[u]<1) continue;
    // forbidden vertices (R2 c)
    int forb=0;
    for(int a=0;a<nq;a++){
      int bad=0;
      for(int b=0;b<nq&&!bad;b++) for(int j=1;j<=6&&!bad;j++) if((pathJ[a][b]>>j)&1)
        for(int v=0;v<NU;v++) if(((lam[b]>>v)&1)&&PO[v][u][7-j][j+1]){bad=1;break;}
      if(bad) forb|=1<<a;
    }
    int E[64],ne=0;
    for(int e=0;e<nedges;e++){int a=ea[e],b=eb[e]; if(!((lam[a]>>u)&1)&&!((lam[b]>>u)&1)) E[ne++]=(1<<a)|(1<<b);}
    int ok[256]; int cnt=0;
    for(int S=0;S<(1<<nq);S++){
      ok[S]=0;
      if(S&forb) continue;
      int cov=1; for(int e=0;e<ne;e++) if(!(S&E[e])){cov=0;break;}
      if(!cov) continue;
      int p7=0;
      for(int a=0;a<nq&&!p7;a++) if((S>>a)&1) for(int b=a+1;b<nq;b++) if(((S>>b)&1)&&((pathJ[a][b]>>7)&1)){p7=1;break;}
      if(p7) continue;
      ok[S]=1;
    }
    for(int S=0;S<(1<<nq);S++) if(ok[S]){
      int mn=1;
      for(int T=(S-1)&S;;T=(T-1)&S){ if(T!=S&&ok[T]){mn=0;break;} if(T==0)break; }
      // also check T=0 handled: loop above handles T=(S-1)&S start; if S==0 loop: T=(−1)&0=0 -> T!=S false; break
      if(mn){A[u][nA[u]++]=S; if(popc(S)<minsz[u]) minsz[u]=popc(S);}
    }
    if(nA[u]==0){*why=2;return 0;}
  }
  // R5
  if(useR[5]) for(int u=0;u<NU;u++) if(w[u]>=1){
    if(w[u]*minsz[u]>avail){*why=5;return 0;}
  }
  // R3
  if(useR[3]) for(int u=0;u<NU;u++) for(int v=u;v<NU;v++){
    if(w[u]<1||w[v]<1) continue;
    int okpair;
    if(u==v) okpair=(w[u]>=2); else okpair=(w[u]>=2||w[v]>=2);
    if(!okpair) continue;
    // bad(a,b)
    int bm[MAXQ]; // for a: mask of b bad
    for(int a=0;a<nq;a++){bm[a]=0; for(int b=0;b<nq;b++) for(int j=1;j<=5;j++) if((pathJ[a][b]>>j)&1) if(PO[v][u][6-j][j+2]){bm[a]|=1<<b;break;}}
    int found=0;
    for(int i=0;i<nA[u]&&!found;i++) for(int i2=0;i2<nA[v]&&!found;i2++){
      int S=A[u][i],T=A[v][i2]; int bad=0;
      for(int a=0;a<nq;a++) if(((S>>a)&1)&&(bm[a]&T)){bad=1;break;}
      if(!bad) found=1;
    }
    if(!found){*why=3;return 0;}
  }
  return 1;
}

int whycount[8];
void rec(int idx){
  nodes++;
  if(idx==nq){
    r1leaves++;
    int why=0;
    if(check_full(&why)){
      survivors++;
      if(example_printed<3){
        example_printed++;
        printf("SURV lam:"); for(int b=0;b<nq;b++) printf(" %x",lam[b]); printf("\n");
      }
    } else whycount[why]++;
    return;
  }
  int a=order[idx];
  for(int la=0;la<NL;la++){
    if(badself[a][la]) continue;
    if(popc(la)+degq[a]>DELTA) continue;
    int ok=1;
    for(int i=0;i<idx;i++){int b=order[i]; if((badmask[a][b][la]>>lam[b])&1){ok=0;break;}}
    if(!ok) continue;
    int kk=0;
    for(int u=0;u<NU;u++) if((la>>u)&1){ if(ksum[u]+1>cap[u]) {ok=0;break;} }
    if(!ok) continue;
    lam[a]=la; for(int u=0;u<NU;u++) if((la>>u)&1) ksum[u]++;
    rec(idx+1);
    for(int u=0;u<NU;u++) if((la>>u)&1) ksum[u]--;
    if(survivors>=LIMIT) return;
  }
}

int main(int argc,char**argv){
  if(getenv("DELTA")) DELTA=atoi(getenv("DELTA"));
  if(argc>1) LIMIT=atoll(argv[1]);
  if(argc>2){ for(int i=0;i<6;i++) useR[i]=(argv[2][i]=='1'); }
  if(scanf("%d",&nq)!=1) return 1;
  for(int i=0;i<nq;i++) scanf("%d",&cqadj[i]);
  for(int i=0;i<NU;i++) scanf("%d",&cap[i]);
  for(int i=0;i<NU;i++) scanf("%d",&mv[i]);
  for(int i=0;i<NU;i++) scanf("%d",&uadj[i]);
  for(int v=0;v<NU;v++)for(int u=0;u<NU;u++)for(int L=0;L<10;L++)for(int s=0;s<10;s++){int x;scanf("%d",&x);PO[v][u][L][s]=x;}
  nedges=0; for(int a=0;a<nq;a++){degq[a]=popc(cqadj[a]); for(int b=a+1;b<nq;b++) if((cqadj[a]>>b)&1){ea[nedges]=a;eb[nedges]=b;nedges++;}}
  for(int a=0;a<nq;a++) dfs_paths(a,a,1<<a,1);
  for(int a=0;a<nq;a++){
    for(int la=0;la<NL;la++){
      badself[a][la]=r1bad(a,a,la,la)&&useR[1];
      for(int b=0;b<nq;b++) if(b!=a){
        unsigned int mk=0;
        if(useR[1]) for(int lb=0;lb<NL;lb++) if(r1bad(a,b,la,lb)) mk|=1<<lb;
        badmask[a][b][la]=mk;
      }
    }
  }
  // order: BFS-ish by degree
  for(int i=0;i<nq;i++) order[i]=i;
  if(argc>3){ // check mode: read a labelling, report which rule rejects it
    for(int b=0;b<nq;b++) scanf("%d",&lam[b]);
    int bad1=0;
    for(int a=0;a<nq;a++){ if(badself[a][lam[a]]) bad1=1; for(int b=0;b<nq;b++) if(b!=a && ((badmask[a][b][lam[a]]>>lam[b])&1)) bad1=1; }
    int why=0; int pass=0;
    if(bad1) why=1; else pass=check_full(&why);
    printf("LABEL pass=%d why=%d\n",pass,bad1?1:why);
    return 0;
  }
  rec(0);
  printf("RESULT survivors=%lld r1leaves=%lld nodes=%lld why2=%d why3=%d why4=%d why5=%d\n",survivors,r1leaves,nodes,whycount[2],whycount[3],whycount[4],whycount[5]);
  return 0;
}
