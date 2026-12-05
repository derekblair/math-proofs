// [HP] Ramsey (s,t) local search: min-conflicts edge flipping with tabu (Cremer-style repair).
// usage: rls in.txt s t secs seed out.txt [addvertex_copy_of(-1 none)] [cap]
// in.txt: n then n rows of 0/1 (1 = red). Conflicts = #red K_s + #blue K_t (counted up to cap per edge eval).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#define W 4
typedef struct{uint64_t w[W];} bs;
static int n,S,T; static bs R[256],B[256]; static long cap=2000;
static unsigned long long rs=88172645463325252ULL; static inline unsigned long long rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static inline int pc(const bs*a){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(a->w[i]);return c;}
static inline void andb(bs*r,const bs*a,const bs*b){for(int i=0;i<W;i++)r->w[i]=a->w[i]&b->w[i];}
static inline int get(const bs*a,int v){return (a->w[v>>6]>>(v&63))&1;}
static inline void setb(bs*a,int v){a->w[v>>6]|=1ULL<<(v&63);} static inline void clr(bs*a,int v){a->w[v>>6]&=~(1ULL<<(v&63));}
static long cnt; static bs*G;
// count k-cliques inside P (vertices > prior chosen handled by removing as we go)
static void rec(bs P,int k){
  if(cnt>=cap) return;
  if(k==0){cnt++;return;}
  if(pc(&P)<k) return;
  while(1){ int i=0; while(i<W&&!P.w[i]) i++; if(i==W) return;
    int v=i*64+__builtin_ctzll(P.w[i]); clr(&P,v);
    if(pc(&P)+1<k) return;
    bs Q; andb(&Q,&P,&G[v]); rec(Q,k-1); if(cnt>=cap) return; }
}
static long cliques_with_edge(bs*Gc,int u,int v,int k){ bs P; andb(&P,&Gc[u],&Gc[v]); cnt=0; G=Gc; rec(P,k-2); return cnt;}
// find one monochromatic clique (returns colour 0 red /1 blue, fills cl) or -1
static int found[64],fk; static int fsearch(bs P,int k,int d){ if(k==0) return 1; if(pc(&P)<k) return 0;
  // random start order for diversity
  while(1){int i=0;while(i<W&&!P.w[i])i++; if(i==W)return 0; int v=i*64+__builtin_ctzll(P.w[i]); clr(&P,v);
    if(pc(&P)+1<k) return 0; bs Q; andb(&Q,&P,&G[v]); found[d]=v; if(fsearch(Q,k-1,d+1)) return 1;}}
static int perm[256];
static int find_conflict(int*col){
  // try from random vertex: cliques containing vertex x
  int start=rnd()%n; int r0=rnd()&1;
  for(int c=0;c<2;c++){ int cc=(c+r0)&1; bs*Gc=cc?B:R; int k=cc?T:S;
    for(int o=0;o<n;o++){int x=(start+o)%n; bs P=Gc[x]; G=Gc; found[0]=x; if(fsearch(P,k-1,1)){*col=cc;fk=k;return 1;}}}
  return 0;
}
static long total_conf(){ long t=0; long sc=cap; cap=10000000; bs P; for(int c=0;c<2;c++){ bs*Gc=c?B:R; int k=c?T:S; memset(&P,0,sizeof P); for(int i=0;i<n;i++)setb(&P,i); cnt=0; G=Gc; rec(P,k); t+=cnt;} cap=sc; return t;}
static void flip(int u,int v){ if(get(&R[u],v)){clr(&R[u],v);clr(&R[v],u);setb(&B[u],v);setb(&B[v],u);} else {clr(&B[u],v);clr(&B[v],u);setb(&R[u],v);setb(&R[v],u);} }
static int tabu[256][256];
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); S=atoi(argv[2]); T=atoi(argv[3]); double secs=atof(argv[4]); rs^=atoll(argv[5])*0x9E3779B97F4A7C15ULL; const char*out=argv[6];
  int copy=argc>7?atoi(argv[7]):-1; if(argc>8) cap=atol(argv[8]);
  int n0; if(fscanf(f,"%d",&n0)!=1) return 2; char row[300];
  n=n0+(copy>=0?1:0); memset(R,0,sizeof R); memset(B,0,sizeof B);
  for(int i=0;i<n0;i++){ if(fscanf(f,"%s",row)!=1) return 3; for(int j=0;j<n0;j++) if(j!=i){ if(row[j]=='1') setb(&R[i],j); else setb(&B[i],j);} }
  if(copy>=0){ int x=n0; for(int j=0;j<n0;j++){ if(j==copy){ if(rnd()&1){setb(&R[x],j);setb(&R[j],x);} else {setb(&B[x],j);setb(&B[j],x);} continue;}
      if(get(&R[copy],j)){setb(&R[x],j);setb(&R[j],x);} else {setb(&B[x],j);setb(&B[j],x);} } }
  clock_t t0=clock(); long it=0; long bestc=1L<<60; char bestout[512]; snprintf(bestout,512,"%s.best",out);
  printf("start conflicts=%ld\n",total_conf()); fflush(stdout);
  while((double)(clock()-t0)/CLOCKS_PER_SEC<secs){
    int col; if(!find_conflict(&col)){ printf("VALID at it=%ld\n",it); FILE*g=fopen(out,"w"); fprintf(g,"%d\n",n); for(int i=0;i<n;i++){for(int j=0;j<n;j++) fputc(get(&R[i],j)?'1':'0',g); fputc('\n',g);} fclose(g); return 0; }
    it++;
    // evaluate each edge of the found clique
    int k=fk, bu=-1,bv=-1; long bd=1L<<60; int ties=0;
    for(int a=0;a<k;a++)for(int b=a+1;b<k;b++){ int u=found[a],v=found[b];
      if(tabu[u][v]>it && 0) continue;
      bs*Gc=col?B:R; bs*Go=col?R:B; int kc=col?T:S, ko=col?S:T;
      long lose=cliques_with_edge(Gc,u,v,kc);
      // gain if flipped: cliques in other colour containing (u,v) after flip = cliques of size ko-2 in common other-colour nbhd
      long gain=cliques_with_edge(Go,u,v,ko);
      long d=gain-lose; if(tabu[u][v]>it) d+=1000000;
      if(d<bd||(d==bd&&(rnd()%(++ties))==0)){ if(d<bd) ties=1; bd=d;bu=u;bv=v;} }
    flip(bu,bv); int ten=5+rnd()%10; tabu[bu][bv]=tabu[bv][bu]=it+ten;
    if(it%2000==0){ long tc=total_conf(); if(tc<bestc){bestc=tc; FILE*g=fopen(bestout,"w"); fprintf(g,"%d\n",n); for(int i=0;i<n;i++){for(int j=0;j<n;j++) fputc(get(&R[i],j)?'1':'0',g); fputc('\n',g);} fclose(g);}
      printf("it=%ld conflicts=%ld best=%ld t=%.0fs\n",it,tc,bestc,(double)(clock()-t0)/CLOCKS_PER_SEC); fflush(stdout);}
  }
  printf("TIMEOUT it=%ld conflicts(total, capped?)=%ld\n",it,total_conf()); return 1;
}
