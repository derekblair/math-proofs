/* Quagmire independent D=5 column/type enumerator + exact checker.
   Written from CoupledSuffixConeGap.md s1-3, GroupedEnhancedCone.md and the
   GroupedEnhancedD5Certificate.md format note only. No code shared with
   grouped-enhanced-d5-*.cjs.  Exact integer arithmetic (int64 counts with
   overflow guards, __int128 dot products).
   Protocol (stdin lines):
     C m w0..w_{m-1} kind nW idx val ...   -> check certificate (kind O or G)
     S m w0..w_{m-1}                       -> SAT validity of prefix (horizon m+8)
     T m w0..w_{m-1}                       -> terminal exact rows (all 3C-E)
     P m w0..w_{m-1} kind                  -> print roster columns (for own cert search)
     R m w0..w_{m-1}                       -> roster counts only
   Options via env: QUAG_DROP_TYPE=k drops the k-th ordinary type (neg control),
                    QUAG_NOTRUNC=1 disables z-truncation for ordinary types (variant). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define DD 5
#define BW 9
#define NT 10
#define MAXM 16
#define MAXR 400
typedef long long ll; typedef __int128 i128;
static int m, w[MAXM];
static int incI[MAXM][MAXM], incX[MAXM][NT], cc[NT], predA[NT], predInt[MAXM], F3[NT];
static int nInt, nCross, nrows, rowInt[MAXM][MAXM], rowCross[MAXM][NT], rowExt[NT][NT];
static int dropType=-1, noTrunc=0, shortMode=0; static long catZ,catD,catS;
static void die(const char*s){fprintf(stderr,"FATAL %s\n",s);exit(2);}
static void setup(void){
  memset(incI,0,sizeof incI); memset(incX,0,sizeof incX); memset(F3,0,sizeof F3);
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){int d=j-i; incI[i][j]=incI[j][i]=(d<=BW)?((w[i]>>(d-1))&1):0;}
  for(int i=0;i<m;i++)for(int t=0;t<NT;t++){int d=m+t-i; incX[i][t]=(d<=BW)?((w[i]>>(d-1))&1):0;}
  for(int t=0;t<NT;t++){cc[t]=0;predA[t]=0;for(int i=0;i<m;i++){cc[t]+=incX[i][t]; if(!incX[i][t])predA[t]|=1<<i;}}
  for(int j=0;j<m;j++){predInt[j]=0;for(int i=0;i<j;i++)if(!incI[i][j])predInt[j]|=1<<i;}
  for(int s=0;s<NT;s++)for(int t=s+1;t<NT;t++)for(int i=0;i<m;i++) if(!incX[i][s]&&incX[i][t]){F3[s]|=1<<t;F3[t]|=1<<s;}
  int idx=0;
  for(int j=0;j<m;j++)for(int i=0;i<j;i++) if(incI[i][j]) rowInt[i][j]=idx++; else rowInt[i][j]=-1;
  nInt=idx;
  for(int i=0;i<m;i++)for(int t=0;t<NT;t++) if(m+t-i<=BW && incX[i][t]) rowCross[i][t]=idx++; else rowCross[i][t]=-1;
  nCross=idx-nInt;
  for(int t=0;t<NT;t++)for(int s=0;s<t;s++) rowExt[s][t]=idx++;
  nrows=idx; if(nrows>MAXR) die("rows");
}
/* ---- interleaving DP of A with chain r ---- */
static ll Fv[1<<MAXM][7], Gv[1<<MAXM][7];
typedef struct { ll E; ll v[MAXR]; } Part; /* v: internal+cross signed rows */
static void interleave(const int*r,int k,Part*P){
  int full=(1<<m)-1;
  for(int S=0;S<=full;S++)for(int q=0;q<=k;q++){Fv[S][q]=0;Gv[S][q]=0;}
  Fv[0][0]=1;
  for(int S=0;S<=full;S++)for(int q=0;q<=k;q++){ll f=Fv[S][q]; if(!f)continue;
    for(int a=0;a<m;a++) if(!(S>>a&1) && (predInt[a]&~S)==0) Fv[S|1<<a][q]+=f;
    if(q<k && (predA[r[q]]&~S)==0) Fv[S][q+1]+=f; }
  Gv[full][k]=1;
  for(int S=full;S>=0;S--)for(int q=k;q>=0;q--){ ll g=0;
    if(S==full&&q==k){continue;}
    for(int a=0;a<m;a++) if(!(S>>a&1) && (predInt[a]&~S)==0) g+=Gv[S|1<<a][q];
    if(q<k && (predA[r[q]]&~S)==0) g+=Gv[S][q+1];
    Gv[S][q]=g; }
  ll E=Fv[full][k]; if(E!=Gv[0][0]) die("FG mismatch"); if(E<=0) die("E<=0");
  if(E>((ll)1<<40)) die("E overflow guard");
  static ll Cc[MAXM][MAXM], Xc[MAXM][6];
  memset(Cc,0,sizeof Cc); memset(Xc,0,sizeof Xc);
  for(int S=0;S<=full;S++)for(int q=0;q<=k;q++){ll f=Fv[S][q]; if(!f)continue;
    for(int j=0;j<m;j++) if(!(S>>j&1) && (predInt[j]&~S)==0){ ll c=f*Gv[S|1<<j][q]; if(!c)continue;
      for(int i=0;i<j;i++) if(!(S>>i&1)) Cc[i][j]+=c; }
    if(q<k && (predA[r[q]]&~S)==0){ ll c=f*Gv[S][q+1]; if(c) for(int i=0;i<m;i++) if(!(S>>i&1)) Xc[i][q]+=c; } }
  P->E=E;
  for(int j=0;j<m;j++)for(int i=0;i<j;i++) if(rowInt[i][j]>=0) P->v[rowInt[i][j]]=3*Cc[i][j]-E;
  for(int i=0;i<m;i++)for(int t=0;t<NT;t++) if(rowCross[i][t]>=0){
    int p=-1; for(int q=0;q<k;q++) if(r[q]==t) p=q;
    P->v[rowCross[i][t]] = (p>=0)? 3*Xc[i][p]-E : -E; }
}
/* memo of interleave by chain key */
#define KEYN 161051
static int memoStamp[KEYN], curStamp=1; static Part* memoP[KEYN];
static Part* getPart(const int*r,int k){ int key=0,b=1; for(int q=0;q<k;q++){key+=(r[q]+1)*b;b*=11;}
  if(memoStamp[key]!=curStamp){ if(!memoP[key]) memoP[key]=malloc(sizeof(Part)); interleave(r,k,memoP[key]); memoStamp[key]=curStamp;}
  return memoP[key]; }
/* column store */
static ll *cols=NULL; static long ncols=0; static size_t capll=0;
static ll* newcol(void){ size_t need=(size_t)(ncols+1)*nrows; if(need>capll){capll=capll?capll*2:((size_t)1<<20); while(capll<need)capll*=2; cols=realloc(cols,sizeof(ll)*capll); if(!cols)die("oom");}
  return cols+(size_t)(ncols++)*nrows; }
static void fillcol(ll*c,const int*o,int len,int Tmask,int useT){
  /* o: observed order; interleave chain = prefix before first cc==0 element */
  int k=0; while(k<len && cc[o[k]]>0) k++;
  if(noTrunc && !useT) { /* variant: interleave whole o anyway (z placed after all A automatically) */ }
  Part*P=getPart(o,k); ll E=P->E;
  for(int x=0;x<nInt+nCross;x++) c[x]=P->v[x];
  int pos[NT]; for(int t=0;t<NT;t++)pos[t]=-1; for(int q=0;q<len;q++)pos[o[q]]=q;
  for(int t=0;t<NT;t++)for(int s=0;s<t;s++){ int L;
    if(useT) L = ((Tmask>>t&1) && (!(Tmask>>s&1) || pos[t]<pos[s]));
    else L = (pos[t]>=0 && (pos[s]<0 || pos[t]<pos[s]));
    c[rowExt[s][t]] = L? 2*E : -E; }
}
/* ---- ordinary types ---- */
static long nOtypes;
static int existMask(int used){ int mx=-1; for(int t=0;t<NT;t++) if(used>>t&1) mx=t;
  int e=(mx>=0)?((1<<(mx+1))-1):0; for(int t=0;t<NT;t++) if(cc[t]>0) e|=1<<t; return e; }
static int degOK(const int*forced,int ex){ for(int v=0;v<NT;v++) if(ex>>v&1){ if(cc[v]+__builtin_popcount(forced[v]&ex)>DD) return 0;} return 1; }
static int ccAbove(int L){ for(int u=L;u<NT;u++) if(cc[u]>0) return 1; return 0; }
static long catCnt[16];
static int printTypes=0;
static void emitO(const int*o,int len){ if(printTypes){ int k=0; while(k<len && cc[o[k]]>0) k++; for(int q=0;q<len;q++) printf("%s%d",q?",":"",o[q]); printf("|%d;",k);} 
  { int last=o[len-1]; int z=(cc[last]==0); int has9=0,has8=0; for(int q=0;q<len;q++){if(o[q]==9)has9=1; if(o[q]==8)has8=1;}
    if(z) catCnt[0]++; else catCnt[1]++; if(z&&len==DD) catCnt[2]++; if(has9) catCnt[3]++; if(has8) catCnt[4]++; if(z&&len==1) catCnt[5]++;
    int mx=0; for(int q=0;q<len;q++) if(o[q]-q>mx) mx=o[q]-q; catCnt[6+ (mx>5?5:mx)]++;
    if(z){ int zl=last; int allbelow=1; for(int q=0;q<zl;q++){int in=0; for(int p=0;p<len;p++) if(o[p]==q) in=1; if(!in) allbelow=0;} if(allbelow) catCnt[12]++; }
    if(z && m+last-(m-1)>BW) catCnt[13]++; }
  long id=nOtypes++; if(id==dropType) return; ll*c=newcol(); fillcol(c,o,len,0,0); }
static void dfsO(int*o,int len,int used,int*forced){
  if(len>0){
    int last=o[len-1];
    if(cc[last]==0 && !noTrunc){ emitO(o,len); return; }
    if(len==DD){ emitO(o,len); return; }
    if(used==(1<<len)-1 && !ccAbove(len)){ if(shortMode!=1) emitO(o,len); if(shortMode==2) return; } /* short complete tail */
  }
  for(int t=0;t<NT;t++){ if(used>>t&1) continue;
    int f2[NT]; memcpy(f2,forced,sizeof f2);
    for(int s=0;s<t;s++) if(!(used>>s&1)){ f2[s]|=1<<t; f2[t]|=1<<s; }
    int u2=used|1<<t; if(!degOK(f2,existMask(u2))) continue;
    o[len]=t; dfsO(o,len+1,u2,f2); }
}
static void rosterO(void){ int o[NT]; int forced[NT]; for(int v=0;v<NT;v++) forced[v]=F3[v];
  nOtypes=0; ncols=0; if(degOK(forced,existMask(0))) dfsO(o,0,0,forced); }
/* ---- grouped ---- */
static long nGcand, nGdistinct;
static ll gacc[MAXR];
static int Tel[NT], Tn, Qcomp[NT][NT];
static void linext(int*g,int len,int placed,int Tmask){
  if(len==Tn){ ll tmp[MAXR]; fillcol(tmp,g,len,Tmask,1); for(int x=0;x<nrows;x++){ gacc[x]+=tmp[x]; if(gacc[x]>((ll)1<<60)||gacc[x]<-((ll)1<<60)) die("gacc overflow"); } return; }
  for(int a=0;a<Tn;a++){ if(placed>>a&1) continue; int ok=1;
    for(int b=0;b<a;b++) if(!(placed>>b&1) && Qcomp[b][a]){ok=0;break;}
    if(!ok) continue; g[len]=Tel[a]; linext(g,len+1,placed|1<<a,Tmask); }
}
static ll gcdll(ll a,ll b){ if(a<0)a=-a; if(b<0)b=-b; while(b){ll t=a%b;a=b;b=t;} return a; }
/* simple hash set of normalized columns for distinct count */
#define HS (1<<22)
static uint64_t *hset=NULL; static int hstamp_dummy;
static uint64_t hashcol(const ll*c){ uint64_t h=1469598103934665603ULL; for(int x=0;x<nrows;x++){ h^=(uint64_t)c[x]; h*=1099511628211ULL; h^=h>>29;} return h|1; }
static void doT(int Tmask,int ex){
  Tn=0; for(int t=0;t<NT;t++) if(Tmask>>t&1) Tel[Tn++]=t;
  int forced[NT]; for(int v=0;v<NT;v++) forced[v]=F3[v];
  for(int a=0;a<Tn;a++){int t=Tel[a]; for(int s=0;s<t;s++) if(!(Tmask>>s&1)){forced[s]|=1<<t;forced[t]|=1<<s;}}
  for(int v=0;v<NT;v++) if((ex>>v&1)&&!(Tmask>>v&1)) if(cc[v]+__builtin_popcount(forced[v]&ex)>DD) return;
  int np=0, pa[45], pb[45];
  for(int b=0;b<Tn;b++)for(int a=0;a<b;a++){pa[np]=a;pb[np]=b;np++;}
  for(int bits=0;bits<(1<<np);bits++){ /* bit=1 -> comparable a<b */
    int bad=0;
    for(int p=0;p<np;p++){ int a=pa[p],b=pb[p]; int c=(bits>>p)&1; Qcomp[a][b]=c; if(c && (F3[Tel[a]]>>Tel[b]&1)) bad=1; }
    if(bad) continue;
    for(int a=0;a<Tn&&!bad;a++)for(int b=a+1;b<Tn&&!bad;b++)for(int c=b+1;c<Tn;c++) if(Qcomp[a][b]&&Qcomp[b][c]&&!Qcomp[a][c]){bad=1;break;}
    if(bad) continue;
    for(int a=0;a<Tn&&!bad;a++){ int t=Tel[a]; int dq=0; for(int b=0;b<Tn;b++) if(b!=a){int x=a<b?a:b,y=a<b?b:a; if(!Qcomp[x][y]) dq++;}
      int dout=__builtin_popcount(forced[t]&ex&~Tmask); if(cc[t]+dq+dout>DD) bad=1; }
    if(bad) continue;
    nGcand++;
    memset(gacc,0,sizeof(ll)*nrows); int g[NT]; linext(g,0,0,Tmask);
    ll gg=0; for(int x=0;x<nrows;x++) gg=gcdll(gg,gacc[x]); if(gg==0) die("zero grouped col");
    ll*c=newcol(); for(int x=0;x<nrows;x++) c[x]=gacc[x]/gg;
  }
}
static void rosterG(void){ nGcand=0; ncols=0;
  for(int T=0;T<(1<<NT);T++){ int pc=__builtin_popcount(T); int mx=31-__builtin_clz(T|1);
    int isShort = (pc<DD && T==(1<<pc)-1 && pc>=1 && !ccAbove(pc));
    if(!(pc==DD || isShort)) continue;
    int ex = isShort ? T : existMask(T);
    (void)mx; doT(T,ex); }
}
static long distinctCols(void){ /* count distinct columns */
  if(!hset){hset=calloc(HS,sizeof(uint64_t));}
  static uint64_t* used[1]; (void)used; long nd=0;
  uint64_t *keys=malloc(sizeof(uint64_t)*(ncols+1));
  for(long i=0;i<ncols;i++) keys[i]=hashcol(cols+(size_t)i*nrows);
  /* sort keys */
  int cmp(const void*a,const void*b){uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b;return x<y?-1:x>y;}
  qsort(keys,ncols,sizeof(uint64_t),cmp);
  for(long i=0;i<ncols;i++) if(i==0||keys[i]!=keys[i-1]) nd++;
  free(keys); return nd; }
/* ---- SAT validity (exact, horizon m+8) ---- */
static int H, inc2[MAXM+BW+1][MAXM+BW+1], known2[MAXM+BW+1][MAXM+BW+1];
static int uvA[64], uvB[64], nuv;
static int consistent(void){
  /* degree: count assigned-1; unknown treated as 0 (lower bound) */
  for(int v=0;v<H;v++){int d=0; for(int u=0;u<H;u++) if(u!=v && known2[v][u] && inc2[v][u]) d++; if(d>DD) return 0;}
  /* clauses with all three known */
  for(int i=0;i<H;i++)for(int k=i+2;k<H&&k<=i+BW;k++){ if(!(known2[i][k]&&inc2[i][k])) continue;
    for(int j=i+1;j<k;j++){ int a=known2[i][j]? inc2[i][j]:-1, b=known2[j][k]?inc2[j][k]:-1;
      if(a==0&&b==0) return 0; } }
  return 1; }
static int sat(int p){
  if(!consistent()) return 0;
  if(p==nuv) return 1;
  int a=uvA[p],b=uvB[p];
  for(int val=0;val<2;val++){ known2[a][b]=known2[b][a]=1; inc2[a][b]=inc2[b][a]=val; if(sat(p+1)) {known2[a][b]=known2[b][a]=0; return 1;} }
  known2[a][b]=known2[b][a]=0; return 0; }
static int satValid(void){
  H=m+BW; /* vertices 0..m+8 */
  for(int a=0;a<H;a++)for(int b=0;b<H;b++){inc2[a][b]=0;known2[a][b]=1;}
  for(int i=0;i<m;i++)for(int d=1;d<=BW;d++){int j=i+d; if(j<H){inc2[i][j]=inc2[j][i]=(w[i]>>(d-1))&1;}}
  nuv=0; for(int a=m;a<H;a++)for(int b=a+1;b<H;b++){known2[a][b]=known2[b][a]=0; uvA[nuv]=a;uvB[nuv]=b;nuv++;}
  return sat(0); }

/* own certificate search: single-row then two-row, exact */
static int findCert(char kind, char*out){
  for(int x=0;x<nrows;x++){ int ok=1; for(long c=0;c<ncols;c++) if(cols[(size_t)c*nrows+x]<0){ok=0;break;} if(ok){ sprintf(out,"%c 1 %d 1",kind,x); return 1; } }
  for(int a=0;a<nrows;a++)for(int b=a+1;b<nrows;b++){
    /* need la*va+lb*vb>=0, la,lb>0 ; theta=lb/la in (0,inf): va+theta*vb>=0 */
    ll ln=0,ld=1; int hasHi=0; ll hn=0,hd=1; int ok=1;
    for(long c=0;c<ncols;c++){ ll va=cols[(size_t)c*nrows+a], vb=cols[(size_t)c*nrows+b];
      if(vb>0){ if(va<0){ /* theta >= -va/vb */ if((i128)(-va)*ld > (i128)ln*vb){ln=-va;ld=vb;} } }
      else if(vb<0){ if(va<=0){ok=0;break;} /* theta <= va/(-vb) */ if(!hasHi || (i128)va*hd < (i128)hn*(-vb)){hn=va;hd=-vb;hasHi=1;} }
      else { if(va<0){ok=0;break;} }
      if(hasHi && (i128)ln*hd > (i128)hn*ld){ok=0;break;} }
    if(!ok) continue;
    /* choose theta=lo if lo>0 else (hi if hasHi, else 1) ; need theta>0 */
    ll tn,td; if(ln>0){tn=ln;td=ld;} else if(hasHi){ tn=hn; td=hd; if(tn==0) continue; } else {tn=1;td=1;}
    ll g=gcdll(tn,td); tn/=g; td/=g;
    /* verify exactly */
    int good=1; for(long c=0;c<ncols;c++){ i128 s=(i128)td*cols[(size_t)c*nrows+a]+(i128)tn*cols[(size_t)c*nrows+b]; if(s<0){good=0;break;} }
    if(!good) die("2row verify");
    sprintf(out,"%c 2 %d %lld %d %lld",kind,a,td,b,tn); return 1; }
  return 0; }
int main(void){
  if(getenv("QUAG_SHORTMODE")) shortMode=atoi(getenv("QUAG_SHORTMODE")); char*e=getenv("QUAG_DROP_TYPE"); if(e) dropType=atol(e); if(getenv("QUAG_NOTRUNC")) noTrunc=1;
  char line[1<<16];
  while(fgets(line,sizeof line,stdin)){
    char*p=line; char cmd=*p++; m=strtol(p,&p,10); if(m>MAXM) die("m");
    for(int i=0;i<m;i++) w[i]=strtol(p,&p,10);
    setup(); curStamp++;
    if(cmd=='S'){ printf("%d\n",satValid()); }
    else if(cmd=='T'){ int r0[1]; Part*P=getPart(r0,0); printf("%lld",P->E); for(int x=0;x<nInt;x++) printf(" %lld",P->v[x]); printf("\n"); }
    else if(cmd=='K'){ rosterO(); continue; }
    else if(cmd=='Y'){ printTypes=1; rosterO(); printTypes=0; printf("\n"); rosterG(); printf("%ld %ld\n",nGcand,distinctCols()); }
    else if(cmd=='Q'){ char out[256]; rosterO(); if(ncols>0 && findCert('O',out)){printf("%s\n",out);} else { rosterG(); if(ncols>0 && findCert('G',out)) printf("%s\n",out); else printf("NONE\n"); } }
    else if(cmd=='R'){ rosterO(); long o=nOtypes, od=distinctCols(); rosterG(); long gd=distinctCols(); printf("%ld %ld %ld %ld %d\n",o,od,nGcand,gd,nrows); }
    else if(cmd=='C'||cmd=='P'){
      while(*p==' ')p++; char kind=*p++;
      if(kind=='O') rosterO(); else if(kind=='G') rosterG(); else die("kind");
      if(cmd=='P'){ printf("%d %ld\n",nrows,ncols); for(long c=0;c<ncols;c++){ll*v=cols+(size_t)c*nrows; for(int x=0;x<nrows;x++) printf("%lld%c",v[x],x+1<nrows?' ':'\n');} fflush(stdout); continue; }
      int nW=strtol(p,&p,10); int idx[MAXR]; ll val[MAXR]; int bad=0;
      for(int q=0;q<nW;q++){ idx[q]=strtol(p,&p,10); val[q]=strtoll(p,&p,10); if(idx[q]<0||idx[q]>=nrows||val[q]<=0||val[q]>((ll)1<<40)) bad=1; }
      long neg=0, firstNeg=-1; i128 mn=0; int first=1; long zero=0;
      for(long c=0;c<ncols && !bad;c++){ ll*v=cols+(size_t)c*nrows; i128 s=0; for(int q=0;q<nW;q++) s+=(i128)val[q]*v[idx[q]];
        if(first||s<mn){mn=s;first=0;} if(s<0){neg++; if(firstNeg<0) firstNeg=c;} if(s==0) zero++; }
      long nt = (kind=='O')? nOtypes : nGcand;
      printf("%d %ld %ld %ld %ld %lld %ld %d\n", bad, ncols, nt, neg, firstNeg, (long long)mn, zero, nrows);
    }
    fflush(stdout);
  }
  if(getenv("QUAG_CAT")){ fprintf(stderr,"CAT"); for(int i=0;i<14;i++) fprintf(stderr," %d:%ld",i,catCnt[i]); fprintf(stderr,"\n"); }
  return 0; }
