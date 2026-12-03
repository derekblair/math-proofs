/* INDEP0AB a70.c -- independent re-derivation of cell (7,0) at Delta = D (native, fresh verifier).
   Written from the prose definitions in GATE0A.md / census definitions; no code reused.
   G[U] on 7 vertices (21-bit mask over pairs i<j), cap_x = D - deg_GU(x), need = 7(D-3)+1 - e(GU) + g,
   g = 0..e(GU).  m ranges over all integer vectors 0<=m<=cap with sum m = need (n-monotone closure).
   Filters: W8 (weight-8 cycle, SL connectors on non-edges only), EXT7 (cycles + TP connectors, may also
   replace G-edges), K4P (K4 in G[U], v with >=3 non-nbrs in K, min c>=3, sum c>cap_v).
   Rules: K13P, P3W, P5PAIR, P5P4, P4EDGE.  Output: stats + open-after-filters vectors with rule bitmask. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int D = 9;
static int EI[7][7];           /* pair -> edge index */
static int PI_[21], PJ_[21];
static int perms[5040][7]; static int nperm = 0;
static int pmap[5040][21];
static int adj[7][7];          /* current G[U] */
static int cap[7], m[7], degU[7];
static int c_[7][7], r_[7][7];
static int CAP(int x){ return cap[x]; }

static void genperms(int k, int *p, int used){
  if(k==7){ memcpy(perms[nperm++], p, sizeof(int)*7); return; }
  for(int v=0; v<7; v++) if(!(used>>v&1)){ p[k]=v; genperms(k+1,p,used|1<<v); }
}
static unsigned permask(unsigned mask, int pi){ unsigned r=0; for(int e=0;e<21;e++) if(mask>>e&1) r|=1u<<pmap[pi][e]; return r; }
static unsigned canon(unsigned mask){ unsigned best=0xffffffffu; for(int p=0;p<nperm;p++){ unsigned q=permask(mask,p); if(q<best) best=q; } return best; }

/* ---------- bounds ---------- */
static void compute_bounds(void){
  for(int x=0;x<7;x++) for(int y=0;y<7;y++){ c_[x][y]=0; }
  for(int x=0;x<7;x++) for(int y=0;y<7;y++) if(x!=y && !adj[x][y]){ int t=(m[x]<m[y]?m[x]:m[y])-2; c_[x][y]= t>0?t:0; }
  for(int x=0;x<7;x++) for(int y=0;y<7;y++){
    if(x==y){ r_[x][y]=0; continue; }
    int best=c_[x][y];
    for(int v=0;v<7;v++){ if(v==x||v==y) continue; if(adj[v][x]||adj[v][y]) continue;
      int t=c_[v][x]+c_[v][y]-cap[v]; if(t>best) best=t; }
    r_[x][y]=best;
  }
}
/* ---------- W8 and EXT7 via explicit cycle enumeration on U ---------- */
static int cyc_ok_flag; static int cyc_mode; /* 0 = W8 (SL only, only non-edges become connectors), 1 = EXT7 */
static int cyc_v[8];
static int cmpint(const void*a,const void*b){ return *(int*)a-*(int*)b; }
static int check_cycle(int L){
  int nc = 8-L; if(nc<0||nc>L) return 0;
  int fe[8], nf=0, ge[8], ng=0;
  for(int i=0;i<L;i++){ int a=cyc_v[i], b=cyc_v[(i+1)%L];
    if(!adj[a][b]) fe[nf++] = (cyc_mode==0? c_[a][b] : r_[a][b]); else ge[ng++] = (cyc_mode==0? -1000 : r_[a][b]); }
  if(nf>nc) return 0;
  int ex = nc-nf; if(ex>ng) return 0;
  if(cyc_mode==0 && ex>0) return 0;
  /* choose ex largest ge */
  qsort(ge,ng,sizeof(int),cmpint);
  int rs[8], k=0; for(int i=0;i<nf;i++) rs[k++]=fe[i]; for(int i=0;i<ex;i++) rs[k++]=ge[ng-1-i];
  qsort(rs,k,sizeof(int),cmpint);
  for(int i=0;i<k;i++) if(rs[i] < i+1) return 0;
  return 1;
}
static void cyc_dfs(int len, int used, int L){
  if(cyc_ok_flag) return;
  if(len==L){ if(cyc_v[1] < cyc_v[L-1] && check_cycle(L)) cyc_ok_flag=1; return; }
  for(int v=cyc_v[0]+1; v<7; v++) if(!(used>>v&1)){ cyc_v[len]=v; cyc_dfs(len+1, used|1<<v, L); if(cyc_ok_flag) return; }
}
static int cycle_filter(int mode){
  cyc_mode=mode; cyc_ok_flag=0;
  for(int L=3; L<=7 && !cyc_ok_flag; L++) for(int s=0;s<7 && !cyc_ok_flag;s++){ cyc_v[0]=s; cyc_dfs(1,1<<s,L); }
  return cyc_ok_flag;
}
/* ---------- K4P (3-set cap version, 3 or 4 non-neighbours) ---------- */
static int k4p(void){
  for(int a=0;a<7;a++) for(int b=a+1;b<7;b++) for(int c=b+1;c<7;c++) for(int d=c+1;d<7;d++){
    int K[4]={a,b,c,d}; int ok=1;
    for(int i=0;i<4;i++) for(int j=i+1;j<4;j++) if(!adj[K[i]][K[j]]) ok=0;
    if(!ok) continue;
    for(int v=0;v<7;v++){ if(v==a||v==b||v==c||v==d) continue;
      int nn=0, mn=1000, sum=0;
      for(int i=0;i<4;i++) if(!adj[v][K[i]]){ nn++; int t=c_[v][K[i]]; sum+=t; if(t<mn) mn=t; }
      if((nn==3||nn==4) && mn>=3 && sum>cap[v]) return 1;
    }
  }
  return 0;
}
/* ---------- rules ---------- */
static int r_K13P(void){
  for(int v=0;v<7;v++) for(int u0=0;u0<7;u0++){ if(u0==v) continue;
    for(int x=0;x<7;x++) for(int y=x+1;y<7;y++) for(int z=y+1;z<7;z++){
      if(x==v||y==v||z==v||x==u0||y==u0||z==u0) continue;
      if(!adj[u0][x]||!adj[u0][y]||!adj[u0][z]) continue;
      if(adj[v][x]||adj[v][y]||adj[v][z]) continue;
      int a=c_[v][x], b=c_[v][y], c=c_[v][z];
      if(a>=3&&b>=3&&c>=3&&a+b+c>cap[v]) return 1;
    }}
  return 0;
}
static int r_P3W(void){
  for(int v=0;v<7;v++) for(int x=0;x<7;x++) for(int y=x+1;y<7;y++) for(int z=y+1;z<7;z++){
    if(x==v||y==v||z==v) continue;
    if(adj[v][x]||adj[v][y]||adj[v][z]) continue;
    int t[3]={c_[v][x],c_[v][y],c_[v][z]}; qsort(t,3,sizeof(int),cmpint);
    if(t[0]>=3 && t[1]>=4 && t[0]+t[1]+t[2]>=cap[v]+3 && t[0]+t[2]>cap[v]) return 1;
  }
  return 0;
}
/* path search: x->y, U-vertices distinct, avoid mask; steps: edge (adjacent) or connector (r>=1);
   total vertices L = #U + #connectors; sorted connector r_i >= s+i (i=1..k). */
static int P_L, P_s, P_y, P_avoid;
static int prs[16];
static int path_dfs(int cur, int used, int nU, int k){
  if(nU + k > P_L) return 0;
  for(int u=0;u<7;u++){
    if(used>>u&1) continue; if(P_avoid>>u&1) continue;
    for(int typ=0; typ<2; typ++){
      if(typ==0 && !adj[cur][u]) continue;
      if(typ==1 && r_[cur][u] < 1) continue;
      int nk = k + typ; int nnU = nU+1;
      if(typ==1) prs[k]=r_[cur][u];
      if(u==P_y){
        if(nnU + nk == P_L){
          int t[16]; for(int i=0;i<nk;i++) t[i]=prs[i]; qsort(t,nk,sizeof(int),cmpint);
          int ok=1; for(int i=0;i<nk;i++) if(t[i] < P_s + i + 1) ok=0;
          if(ok) return 1;
        }
        continue;
      }
      if(path_dfs(u, used|1<<u, nnU, nk)) return 1;
    }
  }
  return 0;
}
static int haspath(int x, int y, int L, int s, int avoid){
  if(x==y) return 0;
  P_L=L; P_s=s; P_y=y; P_avoid=avoid;
  if((avoid>>x&1)||(avoid>>y&1)) return 0;
  return path_dfs(x, 1<<x, 1, 0);
}
static int r_P5PAIR(void){
  for(int v=0;v<7;v++) for(int x=0;x<7;x++) for(int y=x+1;y<7;y++){
    if(x==v||y==v) continue; if(adj[v][x]||adj[v][y]) continue;
    if(m[v]<3||m[x]<3||m[y]<3) continue;
    if(haspath(x,y,5,3,1<<v)) return 1;
  }
  return 0;
}
static int r_P5P4(void){
  for(int v=0;v<7;v++) for(int x=0;x<7;x++) for(int y=x+1;y<7;y++){
    if(x==v||y==v) continue; if(adj[v][x]||adj[v][y]) continue;
    int mn = m[x]<m[y]?m[x]:m[y], mx = m[x]>m[y]?m[x]:m[y];
    if(m[v]<2||mn<2||mx<3) continue;
    if(haspath(x,y,5,3,1<<v) && haspath(x,y,4,3,1<<v)) return 1;
  }
  return 0;
}
static int r_P4EDGE(void){
  for(int v1=0;v1<7;v1++) for(int v2=0;v2<7;v2++){ if(v1==v2||!adj[v1][v2]) continue;
    for(int a1=0;a1<7;a1++) for(int a2=0;a2<7;a2++){
      if(a1==a2||a1==v1||a1==v2||a2==v1||a2==v2) continue;
      if(!adj[a1][a2]) continue; if(adj[v1][a1]||adj[v2][a2]) continue;
      int q[4]={m[v1],m[v2],m[a1],m[a2]}; int mn=99,mx=-1; for(int i=0;i<4;i++){ if(q[i]<mn)mn=q[i]; if(q[i]>mx)mx=q[i]; }
      if(mn<3||mx<4) continue;
      if(haspath(a1,a2,4,2,(1<<v1)|(1<<v2))) return 1;
    }}
  return 0;
}
/* ---------- main enumeration ---------- */
static unsigned classes[2000]; static int ncls=0;
static long long tot_vec=0, tot_w8=0, tot_open=0, tot_open_rules=0, tot_rules_alone_open=0, tot_w8open=0;
static long long opn_by_g[64], w8open_by_g[64];
static FILE *fo;
static unsigned curmask; static int cur_cls, cur_g, cur_e, cur_need;
static int sufcap[8];
static void eval_vec(void){
  tot_vec++;
  compute_bounds();
  int w8 = cycle_filter(0);
  int e7 = cycle_filter(1);
  int kp = k4p();
  int rb = 0;
  if(r_K13P()) rb|=1; if(r_P3W()) rb|=2; if(r_P5PAIR()) rb|=4; if(r_P5P4()) rb|=8; if(r_P4EDGE()) rb|=16;
  if(!w8){ tot_w8open++; w8open_by_g[cur_g]++; }
  if(!rb && !w8) tot_rules_alone_open++;   /* closed neither by W8 nor by any of the 5 rules */
  if(!e7 && !kp && !w8){
    tot_open++; opn_by_g[cur_g]++;
    if(rb) tot_open_rules++;
    fprintf(fo,"O %d %u %d %d %d %d %d %d %d %d %d %d\n", cur_cls, curmask, cur_g, cur_need, m[0],m[1],m[2],m[3],m[4],m[5],m[6], rb);
  }
  if(!w8) fprintf(fo,"W %d %u %d %d %d %d %d %d %d %d %d\n", cur_cls, curmask, cur_g, m[0],m[1],m[2],m[3],m[4],m[5],m[6], rb);
  if(!(w8||e7||kp||rb)) fprintf(fo,"X %d %u %d %d %d %d %d %d %d %d\n", cur_cls, curmask, cur_g, m[0],m[1],m[2],m[3],m[4],m[5],m[6]);
}
static void rec(int i, int rem){
  if(i==7){ if(rem==0) eval_vec(); return; }
  int lo = rem - sufcap[i+1]; if(lo<0) lo=0; int hi = cap[i]<rem?cap[i]:rem;
  for(int v=lo; v<=hi; v++){ m[i]=v; rec(i+1, rem-v); }
}
int main(int argc, char**argv){
  if(argc>1) D=atoi(argv[1]);
  const char *outp = argc>2?argv[2]:"a70.out";
  fo=fopen(outp,"w");
  int k=0; for(int i=0;i<7;i++) for(int j=i+1;j<7;j++){ EI[i][j]=EI[j][i]=k; PI_[k]=i; PJ_[k]=j; k++; }
  int p[7]; genperms(0,p,0);
  for(int q=0;q<nperm;q++) for(int e=0;e<21;e++) pmap[q][e]=EI[perms[q][PI_[e]]][perms[q][PJ_[e]]];
  /* classes by edge addition */
  unsigned *lvl = malloc(sizeof(unsigned)*2000); int nl=1; lvl[0]=0; classes[ncls++]=0;
  for(int ecount=0; ecount<21; ecount++){
    unsigned *nx = malloc(sizeof(unsigned)*2000); int nn=0;
    for(int a=0;a<nl;a++) for(int e=0;e<21;e++) if(!(lvl[a]>>e&1)){
      unsigned c=canon(lvl[a]|1u<<e); int f=0; for(int b=0;b<nn;b++) if(nx[b]==c){f=1;break;}
      if(!f) nx[nn++]=c; }
    for(int b=0;b<nn;b++) classes[ncls++]=nx[b];
    free(lvl); lvl=nx; nl=nn;
  }
  fprintf(stderr,"classes=%d\n",ncls);
  fprintf(fo,"# D=%d classes=%d\n",D,ncls);
  int target = 7*(D-3)+1;
  for(int ci=0; ci<ncls; ci++){
    unsigned mask=classes[ci]; int e=__builtin_popcount(mask);
    if(e==21) continue; /* F empty: K7, handled by K7C */
    for(int i=0;i<7;i++){ degU[i]=0; for(int j=0;j<7;j++) adj[i][j]=0; }
    for(int ee=0;ee<21;ee++) if(mask>>ee&1){ adj[PI_[ee]][PJ_[ee]]=adj[PJ_[ee]][PI_[ee]]=1; degU[PI_[ee]]++; degU[PJ_[ee]]++; }
    int scap=0; for(int i=0;i<7;i++){ cap[i]=D-degU[i]; if(cap[i]<0) cap[i]=0; scap+=cap[i]; }
    sufcap[7]=0; for(int i=6;i>=0;i--) sufcap[i]=sufcap[i+1]+cap[i];
    for(int g=0; g<=e; g++){
      int need = target - e + g; if(need>scap) break;
      curmask=mask; cur_cls=ci; cur_g=g; cur_e=e; cur_need=need;
      rec(0,need);
    }
  }
  fprintf(fo,"# tot_vec=%lld w8open=%lld open_after_filters=%lld open_closed_by_rules=%lld notW8_notRule=%lld\n", tot_vec, tot_w8open, tot_open, tot_open_rules, tot_rules_alone_open);
  for(int g=0;g<22;g++) if(opn_by_g[g]||w8open_by_g[g]) fprintf(fo,"# g=%d open_raw=%lld w8open_raw=%lld\n", g, opn_by_g[g], w8open_by_g[g]);
  fclose(fo);
  fprintf(stderr,"done tot_vec=%lld w8open=%lld open=%lld open_closed_by_rules=%lld notW8_notRule=%lld\n", tot_vec, tot_w8open, tot_open, tot_open_rules, tot_rules_alone_open);
  return 0;
}
