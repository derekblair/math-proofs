/* INDEP0AB sccyc.c -- independent check of Lemma SCCyc(L): if all edges of a cycle C_L lie in a strong clique C of a
   graph G, then G contains C8 (L = 9..15).  Only chords among the L cycle vertices matter.  Complete DPLL over the
   strong-clique clauses (pairs of disjoint cycle edges need a G-edge between their endpoints), branching on chord
   options with "earlier options excluded" partitioning; prune on any C8 (checked incrementally through the new chord).
   Prints the number of search nodes and any C8-free model (counterexample). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int L; static uint16_t adj[16]; static int excl[16][16];
static long nodes=0, models=0;
static int ncl; static int cl[200][4][2]; static int clsz[200];
static int path8(int u, int v){ /* simple path u..v with exactly 8 vertices (7 edges) */
  int st[9], it[9]; uint16_t used=1u<<u; int d=0; st[0]=u; it[0]=-1;
  while(d>=0){ int cur=st[d]; int w=it[d]+1;
    for(;w<L;w++) if((adj[cur]>>w&1) && !(used>>w&1)) break;
    if(w>=L){ used&=~(1u<<cur); d--; continue; }
    it[d]=w;
    if(d+1==7){ if(w==v) return 1; continue; }
    if(w==v) continue;
    d++; st[d]=w; it[d]=-1; used|=1u<<w; }
  return 0;
}
static int sat(int c){ for(int k=0;k<clsz[c];k++){ int a=cl[c][k][0], b=cl[c][k][1]; if(adj[a]>>b&1) return 1; } return 0; }
static void search(void){
  nodes++;
  /* choose unsatisfied clause with fewest available options */
  int best=-1, bopt=99;
  for(int c=0;c<ncl;c++){ if(sat(c)) continue; int o=0; for(int k=0;k<clsz[c];k++){ int a=cl[c][k][0], b=cl[c][k][1]; if(!excl[a][b]) o++; }
    if(o<bopt){ bopt=o; best=c; } }
  if(best<0){ models++; printf("C8-FREE MODEL L=%d:",L); for(int i=0;i<L;i++) for(int j=i+1;j<L;j++) if(adj[i]>>j&1) printf(" %d-%d",i,j); printf("\n"); return; }
  if(bopt==0) return;
  int undo[4][2], nu=0;
  for(int k=0;k<clsz[best];k++){ int a=cl[best][k][0], b=cl[best][k][1]; if(excl[a][b]) continue;
    adj[a]|=1u<<b; adj[b]|=1u<<a;
    if(!path8(a,b)) search();
    adj[a]&=~(1u<<b); adj[b]&=~(1u<<a);
    excl[a][b]=excl[b][a]=1; undo[nu][0]=a; undo[nu][1]=b; nu++; }
  for(int i=0;i<nu;i++){ excl[undo[i][0]][undo[i][1]]=excl[undo[i][1]][undo[i][0]]=0; }
}
int main(int argc,char**argv){
  for(L=atoi(argv[1]); L<=atoi(argv[2]); L++){
    memset(adj,0,sizeof adj); memset(excl,0,sizeof excl); nodes=models=0; ncl=0;
    for(int i=0;i<L;i++){ int j=(i+1)%L; adj[i]|=1u<<j; adj[j]|=1u<<i; }
    for(int i=0;i<L;i++) for(int j=i+1;j<L;j++){ int i2=(i+1)%L, j2=(j+1)%L;
      if(i==j||i==j2||i2==j||i2==j2) continue; /* edges (i,i2),(j,j2) disjoint */
      int c[4][2]={{i,j},{i,j2},{i2,j},{i2,j2}}; int s=0; int alreadysat=0;
      for(int k=0;k<4;k++){ int a=c[k][0], b=c[k][1]; if(adj[a]>>b&1){ alreadysat=1; } }
      if(alreadysat) continue;
      for(int k=0;k<4;k++){ cl[ncl][s][0]=c[k][0]; cl[ncl][s][1]=c[k][1]; s++; } clsz[ncl]=s; ncl++; }
    search();
    printf("L=%d clauses=%d nodes=%ld C8free_models=%ld\n",L,ncl,nodes,models); fflush(stdout);
  }
  return 0;
}
