// [HP] Caps in PG(n-1,3) invariant under the order-d subgroup of a Singer cycle (Kramer-Mesner orbits), by iterated local search.
// Points = Z_N (alpha^k), N=(3^n-1)/2; third points of line(p,q): p+Zp(q-p), p+Zp(q-p+N). Orbits = residues mod M=N/d.
// Optional multiplier: if mult=3, also require invariance under Frobenius k->3k (orbit = union of residue classes).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
static int n,Q,N,M,d; static int *Zp; static int *conf; static int *S,ns; static unsigned char *inS;
static int nob,*obstart,*obpts,*obof; static unsigned char *obvalid,*obin; static int **part,*npart; static int *mem,*pos,nm;
static unsigned long long rs=88172645463325252ULL; static inline unsigned long long xr(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static inline int md(long x,int m){x%=m; return x<0?x+m:x;}
static inline void thirds(int p,int q,int*r1,int*r2){int t=md(q-p,N); *r1=md(p+Zp[t],N); *r2=md(p+Zp[t+N],N);}
static void addpt(int p,int dl){ if(dl<0){ inS[p]=0; for(int i=0;i<ns;i++) if(S[i]==p){S[i]=S[--ns];break;} }
  for(int i=0;i<ns;i++){int r1,r2; thirds(p,S[i],&r1,&r2); conf[r1]+=dl; conf[r2]+=dl;}
  if(dl>0){ inS[p]=1; S[ns++]=p; } }
static void addob(int o){ for(int k=obstart[o];k<obstart[o+1];k++) addpt(obpts[k],1); obin[o]=1; pos[o]=nm; mem[nm++]=o; }
static void remob(int o){ obin[o]=0; int p=pos[o]; nm--; mem[p]=mem[nm]; pos[mem[p]]=p; for(int k=obstart[o+1]-1;k>=obstart[o];k--) addpt(obpts[k],-1); }
static int addable(int o){ if(!obvalid[o]||obin[o]) return 0; if(conf[obpts[obstart[o]]]) return 0; for(int j=0;j<npart[o];j++) if(obin[part[o][j]]) return 0; return 1; }
static int *cand;
static void fill(){ for(;;){int nc=0; for(int o=0;o<nob;o++) if(addable(o)) cand[nc++]=o; if(!nc) break; addob(cand[xr()%nc]); } }
int main(int argc,char**argv){ n=atoi(argv[1]); d=atoi(argv[2]); int mult=atoi(argv[3]); int secs=atoi(argv[4]); rs^=(unsigned long long)atoll(argv[5])*2654435761ULL; const char*out=argv[6]; int kmax=argc>7?atoi(argv[7]):4;
  Q=1; for(int i=0;i<n;i++) Q*=3; N=(Q-1)/2; if(N%d){fprintf(stderr,"d must divide N=%d\n",N);return 1;} M=N/d;
  int *pw=malloc(sizeof(int)*(n+1)); pw[0]=1; for(int i=1;i<=n;i++) pw[i]=pw[i-1]*3;
  int *logt=malloc(sizeof(int)*Q); int poly[16];
  // find primitive polynomial: x^n = -sum poly[i] x^i
  for(long c=1;c<Q;c++){ int cc=c; for(int i=0;i<n;i++){poly[i]=cc%3;cc/=3;} if(!poly[0]) continue;
    int v=1,k; for(k=1;k<Q;k++){ int top=v/pw[n-1]; int w=(v%pw[n-1])*3; int r=0; for(int i=0;i<n;i++){int dg=(w/pw[i])%3; dg=((dg-top*poly[i])%3+3)%3; r+=dg*pw[i];} v=r; if(v==1) break; }
    if(k==Q-1) break; }
  int *vecs=malloc(sizeof(int)*(Q-1)); { int v=1; for(int k=0;k<Q-1;k++){ vecs[k]=v; logt[v]=k; int top=v/pw[n-1]; int w=(v%pw[n-1])*3; int r=0; for(int i=0;i<n;i++){int dg=(w/pw[i])%3; dg=((dg-top*poly[i])%3+3)%3; r+=dg*pw[i];} v=r; } }
  Zp=malloc(sizeof(int)*2*N); for(int t=0;t<2*N;t++){ int v=vecs[t]; int dg0=v%3; int u=v-dg0+((dg0+1)%3); Zp[t]= u==0? -1 : logt[u]%N; }
  // orbits
  obof=malloc(sizeof(int)*N); for(int p=0;p<N;p++) obof[p]=-1; nob=0; obstart=malloc(sizeof(int)*(N+1)); obpts=malloc(sizeof(int)*N); int np=0;
  for(int p=0;p<N;p++){ if(obof[p]>=0) continue; obstart[nob]=np; // closure under +M and *mult
    int st=np; obpts[np++]=p; obof[p]=nob;
    for(int h=st;h<np;h++){ int x=obpts[h]; int y1=md(x+M,N); if(obof[y1]<0){obof[y1]=nob;obpts[np++]=y1;} if(mult>1){int y2=(int)md((long)x*mult,N); if(obof[y2]<0){obof[y2]=nob;obpts[np++]=y2;}} }
    nob++; }
  obstart[nob]=np;
  obvalid=calloc(nob,1); obin=calloc(nob,1); part=malloc(sizeof(int*)*nob); npart=calloc(nob,sizeof(int)); int *mark=calloc(nob,sizeof(int)); int stamp=0; int nvalid=0;
  for(int o=0;o<nob;o++){ stamp++; int ok=1; int a=obpts[obstart[o]]; int cap=64; part[o]=malloc(sizeof(int)*cap);
    for(int k=obstart[o];k<obstart[o+1]&&ok;k++){ int q=obpts[k]; if(q==a) continue; int r[2]; thirds(a,q,&r[0],&r[1]);
      for(int j=0;j<2;j++){ int ob=obof[r[j]]; if(ob==o){ok=0;break;} if(mark[ob]!=stamp){mark[ob]=stamp; if(npart[o]==cap){cap*=2;part[o]=realloc(part[o],sizeof(int)*cap);} part[o][npart[o]++]=ob;} } }
    obvalid[o]=ok; nvalid+=ok; }
  fprintf(stderr,"n=%d N=%d d=%d mult=%d orbits=%d valid=%d (orbit size %d)\n",n,N,d,mult,nob,nvalid,obstart[1]-obstart[0]);
  conf=calloc(N+1,sizeof(int)); S=malloc(sizeof(int)*N); inS=calloc(N,1); mem=malloc(sizeof(int)*nob); pos=malloc(sizeof(int)*nob); cand=malloc(sizeof(int)*nob);
  fill(); int best=ns; int *bk=malloc(sizeof(int)*nob); int bn=nm, bsz=ns; memcpy(bk,mem,sizeof(int)*nm);
  time_t st=time(0); long long it=0; fprintf(stderr,"start %d\n",ns);
  #define SAVE { FILE*f=fopen(out,"w"); fprintf(f,"%d %d %d\n",n,N,ns); for(int i=0;i<ns;i++){ int v=vecs[S[i]]; for(int j=0;j<n;j++){fprintf(f,"%d",(v/pw[j])%3);} fprintf(f,"\n"); } fclose(f); }
  SAVE
  while(time(0)-st<secs){ it++; int k=1+xr()%kmax; for(int j=0;j<k&&nm;j++) remob(mem[xr()%nm]); fill();
    if(ns>best){best=ns; SAVE; fprintf(stderr,"it=%lld best=%d (doubled AG(%d,3): %d) t=%lds\n",it,best,n,2*best,(long)(time(0)-st));}
    if(ns>=bsz){bsz=ns;bn=nm;memcpy(bk,mem,sizeof(int)*nm);} else if(xr()%100>=3){ while(nm) remob(mem[nm-1]); for(int t=0;t<bn;t++) addob(bk[t]); } else {bsz=ns;bn=nm;memcpy(bk,mem,sizeof(int)*nm);} }
  printf("final best=%d doubled=%d iters=%lld\n",best,2*best,it); return 0; }
