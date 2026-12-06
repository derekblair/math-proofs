// k4d9 copy (Δ = 9 run: MREQ(E) from mreq9.py: E10:8 E11:7 E12:7 E13-16:6 E17:5); unchanged algorithm.
// (4,3) Q-list completeness search (native, Neon review pending). For a target edge count E (12..17) enumerate labelled
// graphs on 7 vertices by include/exclude branching over the 21 pairs in a fixed order. Leaves:
//   COUNT : included + undecided < E           (no completion has E edges)
//   QH    : the included graph already has no admissible pair and A < Mreq(E)   (QH closes every F; up-closed in edges)
//   SURV  : all pairs decided, exactly E edges, QH not closed -> printed (edge mask) for the isomorphism step.
// QH as qfilter43b: Ham-free = no 7-vertex path between the two; pair (S,T): S,T Ham-free, S|T cover, no p in S,
// p' in T, p != p', joined by a 6-vertex path.
#include <stdio.h>
#include <stdlib.h>
#define N 7
int E,MREQ; int pa[21],pb[21]; unsigned adj[N]; unsigned P7[N],P6[N];
long nodes,lcount,lqh,surv,survIso;
static void dfs(int s,int x,unsigned seen,int len){
  if(len==6) P6[s]|=1u<<x; if(len==7){P7[s]|=1u<<x;return;}
  for(int y=0;y<N;y++) if((adj[x]>>y&1)&&!(seen>>y&1)) dfs(s,y,seen|1u<<y,len+1);
}
static int qhclosed(void){
  for(int i=0;i<N;i++){P6[i]=P7[i]=0;}
  for(int s=0;s<N;s++) dfs(s,s,1u<<s,1);
  static char fr[128]; int A=0;
  for(int S=0;S<128;S++){int ok=1; for(int i=0;i<N&&ok;i++) if((S>>i&1)&&(P7[i]&S)) ok=0; fr[S]=ok; if(ok&&__builtin_popcount(S)>A)A=__builtin_popcount(S);}
  if(A>=MREQ) return 0;
  for(int S=0;S<128;S++) if(fr[S]){
    unsigned X=0; for(int i=0;i<N;i++) if(S>>i&1) X|=P6[i]&~(1u<<i);
    for(int T=0;T<128;T++) if(fr[T]){
      // p in S, p' in T, p != p', 6-path: T must avoid X except... p'=p excluded only for same vertex; X excludes self
      if(T&X) continue;
      unsigned C=S|T; int cov=1; for(int i=0;i<N&&cov;i++) if(!(C>>i&1)&&(adj[i]&~C)) cov=0;
      if(cov) return 0; }
  }
  return 1;
}
int SORTED=0;
static int DI,DJ;
static int degprune(int k){ // WLOG final degrees non-increasing: prune if some i<j has maxdeg(i) < curdeg(j)
  int cur[N]={0},und[N]={0};
  for(int i=0;i<21;i++){ if(i<k){ if(adj[pa[i]]>>pb[i]&1){cur[pa[i]]++;cur[pb[i]]++;} } else {und[pa[i]]++;und[pb[i]]++;} }
  for(int i=0;i<N;i++) for(int j=i+1;j<N;j++) if(cur[i]+und[i]<cur[j]){DI=i;DJ=j; return 1;}
  return 0;
}
long ldeg;
static void rec(int k,int ne){
  nodes++;
  if(SORTED && degprune(k)){ldeg++;printf("D %d %d\n",DI,DJ);return;}
  if(ne+(21-k)<E){lcount++;printf("C\n");return;}
  if(qhclosed()){lqh++;
    unsigned save[N]; for(int i=0;i<N;i++) save[i]=adj[i];
    for(int i=0;i<k;i++){ int a=pa[i],b=pb[i]; if(!(adj[a]>>b&1)) continue;
      adj[a]&=~(1u<<b); adj[b]&=~(1u<<a); if(!qhclosed()){adj[a]|=1u<<b; adj[b]|=1u<<a;} }
    unsigned m=0; for(int i=0;i<21;i++) if(adj[pa[i]]>>pb[i]&1) m|=1u<<i;
    printf("K %u\n",m);
    for(int i=0;i<N;i++) adj[i]=save[i];
    return;}
  if(k==21){ if(ne!=E){lcount++;printf("C\n");return;} // cannot happen: ne+(0)>=E and ne<=E
    surv++; unsigned m=0; for(int i=0;i<21;i++) if(adj[pa[i]]>>pb[i]&1) m|=1u<<i;
    int iso=0; for(int v=0;v<N;v++) if(!adj[v]) iso=1; if(iso) survIso++;
    printf("S %u %d\n",m,iso); return; }
  printf("N\n");
  rec(k+1,ne);
  if(ne<E){ adj[pa[k]]|=1u<<pb[k]; adj[pb[k]]|=1u<<pa[k]; rec(k+1,ne+1); adj[pa[k]]&=~(1u<<pb[k]); adj[pb[k]]&=~(1u<<pa[k]); }
  else { printf("C\n"); }
}
int main(int argc,char**argv){
  E=atoi(argv[1]); MREQ=atoi(argv[2]); SORTED=1; int ord=atoi(argv[3]); int k=0;
  if(ord==0){for(int a=0;a<N;a++) for(int b=a+1;b<N;b++){pa[k]=a;pb[k]=b;k++;}}
  else if(ord==1){for(int b=N-1;b>=1;b--) for(int a=b-1;a>=0;a--){pa[k]=a;pb[k]=b;k++;}}
  else if(ord==2){for(int b=1;b<N;b++) for(int a=0;a<b;a++){pa[k]=a;pb[k]=b;k++;}}
  else {for(int s=1;s<2*N;s++) for(int a=0;a<N;a++){int b=s-a; if(b>a&&b<N){pa[k]=a;pb[k]=b;k++;}}}
  rec(0,0);
  fprintf(stderr,"E=%d MREQ=%d nodes %ld countleaves %ld qhleaves %ld surv %ld (with isolated vertex %ld) degleaves %ld\n",E,MREQ,nodes,lcount,lqh,surv,survIso,ldeg);
}
