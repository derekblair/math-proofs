// independent search for CH(n,L): C8-free graph on n vertices, min degree >=4, containing cycle 0..L-1
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n, L, K=8; // forbidden cycle length K
static long long nodes=0, leaves_dead=0, sols=0, maxsol=1;
typedef struct { unsigned adj[16]; unsigned forb[16]; } St;
static unsigned FULL;
static int pc(unsigned x){return __builtin_popcount(x);}
// is there a simple path a->b with exactly K-1 edges (K vertices) in g, not using direct edge ab?
static int pathK(const unsigned*adj,int cur,int b,unsigned vis,int edges){
  if(edges==K-1) return cur==b;
  unsigned cand=adj[cur]&~vis;
  if(edges==K-2){ // last step must go to b
    return (cand>>b)&1 && !(cur==0&&0);
  }
  cand&=~(1u<<b);
  while(cand){int w=__builtin_ctz(cand);cand&=cand-1; if(pathK(adj,w,b,vis|1u<<w,edges+1)) return 1;}
  return 0;
}
static int closes(const unsigned*adj,int a,int b){
  // path a ... b with K-1 edges; the first step must not be directly to b with ... (K-1>=2 so direct edge not used anyway)
  return pathK(adj,a,b,1u<<a,0);
}
static void propagate(St*s){
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++){
    if((s->adj[a]>>b)&1) continue; if((s->forb[a]>>b)&1) continue;
    if(closes(s->adj,a,b)){ s->forb[a]|=1u<<b; s->forb[b]|=1u<<a; }
  }
}
static void print_graph(const St*s){
  printf("SOLUTION n=%d L=%d edges:",n,L);
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if((s->adj[a]>>b)&1) printf(" %d-%d",a,b);
  printf("\n");
}
static void rec(St*s){
  nodes++;
  propagate(s);
  int best=-1,bestc=99;
  for(int v=0;v<n;v++){
    unsigned allowed=FULL&~s->adj[v]&~s->forb[v]&~(1u<<v);
    if(pc(s->adj[v])+pc(allowed)<4){leaves_dead++;return;}
    if(pc(s->adj[v])<4){int c=pc(allowed); if(c<bestc){bestc=c;best=v;}}
  }
  if(best<0){ sols++; if(sols<=maxsol) print_graph(s); return; }
  int v=best;
  unsigned allowed=FULL&~s->adj[v]&~s->forb[v]&~(1u<<v);
  St base=*s;
  unsigned cand=allowed;
  while(cand){
    int w=__builtin_ctz(cand); cand&=cand-1;
    St t=base;
    t.adj[v]|=1u<<w; t.adj[w]|=1u<<v;
    rec(&t);
    base.forb[v]|=1u<<w; base.forb[w]|=1u<<v; // later children exclude w
  }
}
int main(int argc,char**argv){
  n=atoi(argv[1]); L=atoi(argv[2]); if(argc>3) K=atoi(argv[3]); if(argc>4) maxsol=atoll(argv[4]);
  FULL=(1u<<n)-1;
  St s; memset(&s,0,sizeof s);
  for(int i=0;i<L;i++){int a=i,b=(i+1)%L; s.adj[a]|=1u<<b; s.adj[b]|=1u<<a;}
  // sanity: initial graph (a cycle of length L) must not already contain a K-cycle
  rec(&s);
  printf("RESULT n=%d L=%d K=%d nodes=%lld dead=%lld solutions=%lld\n",n,L,K,nodes,leaves_dead,sols);
  return 0;
}
