// pairsearch2: + leaf bound from dense-freeness: e <= 17 + d+(x) + d+(y) - [xy]+ for every pair x,y (the other 7 span <= 17).
// (3,4) list-free route, C version of pairsearch.py (native, Neon review pending). See pairsearch.py header.
// usage: pairsearch E  -> for every (s0,s1,t1) runs the edge-branching search; prints survivors (graphs with an admissible
// pair, >= E edges, C8-free, dense-free) as adjacency masks, flags whether hub-type.
#include <stdio.h>
#include <stdlib.h>
#define N 9
int E; unsigned adj[N]; unsigned S,T;
long nodes,surv,nonhub;
// enumerate simple paths starting at a, avoiding mask 'av', report (end, vertex count, used mask)
typedef struct {int end,len; unsigned used;} PE;
static PE buf[2][200000]; static int nb[2];
static void ends(int side,int x,unsigned used,int len,int maxl){
  PE*p=&buf[side][nb[side]++]; p->end=x; p->len=len; p->used=used;
  if(len==maxl) return;
  for(int y=0;y<N;y++) if((adj[x]>>y&1)&&!(used>>y&1)) ends(side,y,used|1u<<y,len+1,maxl);
}
static int c8path(int x,int target,unsigned used,int len){ // path ...x, need total 8 vertices ending at target
  if(len==8) return 0;
  for(int y=0;y<N;y++) if((adj[x]>>y&1)&&!(used>>y&1)){
    if(y==target){ if(len+1==8) return 1; else continue; }
    if(c8path(y,target,used|1u<<y,len+1)) return 1;
  }
  return 0;
}
static int witness(int u,int v){ // adj contains uv
  // C8 through uv: path v -> ... -> u with 8 vertices not using edge uv first step
  adj[u]&=~(1u<<v); adj[v]&=~(1u<<u);
  int c=c8path(v,u,(1u<<v),1);
  adj[u]|=1u<<v; adj[v]|=1u<<u;
  if(c) return 1;
  nb[0]=nb[1]=0; ends(0,u,(1u<<u)|(1u<<v),1,6); ends(1,v,(1u<<u)|(1u<<v),1,6);
  for(int i=0;i<nb[0];i++) for(int j=0;j<nb[1];j++){
    PE*a=&buf[0][i],*b=&buf[1][j]; int tot=a->len+b->len; if(tot!=6&&tot!=7) continue;
    unsigned ua=a->used&~(1u<<v), ub=b->used&~(1u<<u); if(ua&ub) continue;
    int x=a->end,y=b->end;
    if(tot==7 && (((S>>x&1)&&(S>>y&1))||((T>>x&1)&&(T>>y&1)))) return 2;
    if(tot==6 && x!=y && (((S>>x&1)&&(T>>y&1))||((T>>x&1)&&(S>>y&1)))) return 3;
  }
  // dense: 7-sets containing u,v
  for(unsigned W=0;W<(1u<<N);W++){ if(__builtin_popcount(W)!=7||!(W>>u&1)||!(W>>v&1)) continue;
    int m=0; for(int i=0;i<N;i++) if(W>>i&1) m+=__builtin_popcount(adj[i]&W);
    if(m/2>=18) return 4; }
  return 0;
}
int np; int pa[64],pb[64]; char st[64];
static int hubtype(void){
  for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++){
    unsigned H=(1u<<a)|(1u<<b)|(1u<<c); int ok=1;
    for(int w=0;w<N&&ok;w++) if(!(H>>w&1) && (adj[w]&~H)) ok=0;
    if(ok) return 1; }
  return 0;
}
int SORTB=0; int DB=0; long ldb=0; int blk[N]; long ldeg;
static int degprune(void){ // WLOG within each block (S&T, S-T, T-S, R) final degrees are non-increasing in label order
  int cur[N]={0},und[N]={0};
  for(int i=0;i<np;i++){ if(st[i]=='i'){cur[pa[i]]++;cur[pb[i]]++;} else if(st[i]=='u'){und[pa[i]]++;und[pb[i]]++;} }
  for(int i=0;i<N;i++) for(int j=i+1;j<N;j++) if(blk[i]==blk[j] && cur[i]+und[i]<cur[j]) return 1;
  return 0;
}
static void rec(int ne,int nu){
  nodes++;
  if(ne+nu<E) return;
  int newx[64],nx=0;
  for(int i=0;i<np;i++) if(st[i]=='u'){
    int a=pa[i],b=pb[i]; adj[a]|=1u<<b; adj[b]|=1u<<a; int w=witness(a,b); adj[a]&=~(1u<<b); adj[b]&=~(1u<<a);
    if(w){st[i]='x'; newx[nx++]=i;}
  }
  int nu2=nu-nx;
  if(DB){ int dp[N]={0}; unsigned P[N]={0};
    for(int i=0;i<np;i++) if(st[i]=='i'||st[i]=='u'){dp[pa[i]]++;dp[pb[i]]++;P[pa[i]]|=1u<<pb[i];P[pb[i]]|=1u<<pa[i];}
    for(int x=0;x<N;x++) for(int y=x+1;y<N;y++) if(17+dp[x]+dp[y]-((P[x]>>y)&1)<E){ ldb++; for(int j=0;j<nx;j++) st[newx[j]]='u'; return; } }
  if(SORTB && degprune()){ ldeg++; for(int j=0;j<nx;j++) st[newx[j]]='u'; return; }
  if(ne+nu2>=E){
    int i; for(i=0;i<np;i++) if(st[i]=='u') break;
    if(i==np){ surv++; int h=hubtype(); if(!h) nonhub++;
      printf("SURV %s",h?"hub":"NONHUB"); for(int w=0;w<N;w++) printf(" %u",adj[w]); printf("\n"); }
    else { int a=pa[i],b=pb[i];
      st[i]='i'; adj[a]|=1u<<b; adj[b]|=1u<<a; rec(ne+1,nu2-1);
      adj[a]&=~(1u<<b); adj[b]&=~(1u<<a); st[i]='x'; rec(ne,nu2-1); st[i]='u'; }
  }
  for(int j=0;j<nx;j++) st[newx[j]]='u';
}
int main(int argc,char**argv){
  E=atoi(argv[1]); long tn=0,ts=0,th=0; SORTB=getenv("SORTB")!=NULL; DB=getenv("DB")!=NULL;
  if(argc>2){ // mode A: S = 0..k-1 (k = argv[2]) 7-path-free, T empty, all pairs candidates
    int k=atoi(argv[2]); S=(1u<<k)-1; T=0; np=0;
    for(int a=0;a<N;a++) for(int b=a+1;b<N;b++){pa[np]=a;pb[np]=b;st[np]='u';np++;}
    for(int w=0;w<N;w++) adj[w]=0; nodes=surv=nonhub=0; rec(0,np);
    printf("MODEA k=%d nodes %ld surv %ld\n",k,nodes,surv); return 0; }
  for(int s0=0;s0<=N;s0++) for(int s1=0;s0+s1<=N;s1++) for(int t1=0;t1<=s1&&s0+s1+t1<=N;t1++){
    int r=N-s0-s1-t1,c=N-r; if(c*(c-1)/2+r*c<E) continue;
    S=(1u<<(s0+s1))-1; T=((1u<<s0)-1)|(((1u<<t1)-1)<<(s0+s1)); unsigned R=((1u<<N)-1)&~(S|T);
    np=0; for(int a=0;a<N;a++) for(int b=a+1;b<N;b++) if(!((R>>a&1)&&(R>>b&1))){pa[np]=a;pb[np]=b;st[np]='u';np++;}
    for(int w=0;w<N;w++){ adj[w]=0; blk[w]= w<s0?0 : w<s0+s1?1 : w<s0+s1+t1?2 : 3; } nodes=surv=nonhub=0; ldeg=0;
    rec(0,np);
    printf("CELL %d %d %d nodes %ld surv %ld nonhub %ld degleaves %ld dbleaves %ld\n",s0,s1,t1,nodes,surv,nonhub,ldeg,ldb); ldb=0; fflush(stdout);
    tn+=nodes; ts+=surv; th+=nonhub;
  }
  printf("TOTAL nodes %ld surv %ld nonhub %ld\n",tn,ts,th);
}
