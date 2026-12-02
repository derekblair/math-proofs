// Big34_9 prototype (native, Neon review pending): labelled 9-vertex graph search, degree-sorted, with up-closed QH leaves.
// usage: gs9 E AMAX QHMIN  (E = min edges, AMAX: QH leaf needs A(I) <= AMAX, QHMIN: test QH only when ne >= QHMIN)
#include <stdio.h>
#include <stdlib.h>
#define N 9
int E,AMAX,QHMIN,CB; unsigned adj[N];
long lcount3,lcount2,nodes,surv,lcount,ldeg,lqh,forbC8,forbD;
int np; int pa[64],pb[64]; char st[64];
static int c8path(int x,int target,unsigned used,int len){
  for(int y=0;y<N;y++) if((adj[x]>>y&1)&&!(used>>y&1)){
    if(y==target){ if(len+1==8) return 1; else continue; }
    if(len+1<8 && c8path(y,target,used|1u<<y,len+1)) return 1;
  }
  return 0;
}
static int makesC8(int u,int v){ return c8path(v,u,1u<<v,1); } // path v..u with 8 vertices in current adj (uv not added)
static int dense(int u,int v){ // adding uv gives a 7-set with >= 18 edges
  for(int a=0;a<N;a++) for(int b=a+1;b<N;b++){ if(a==u||a==v||b==u||b==v) continue;
    unsigned W=((1u<<N)-1)&~(1u<<a)&~(1u<<b); int m=0; for(int i=0;i<N;i++) if(W>>i&1) m+=__builtin_popcount(adj[i]&W);
    if(m/2+1>=18) return 1; }
  return 0;
}
static unsigned P7[N],P6[N];
static void paths(int s,int x,unsigned used,int len){
  if(len==6) P6[s]|=1u<<x; if(len==7){ P7[s]|=1u<<x; return; }
  for(int y=0;y<N;y++) if((adj[x]>>y&1)&&!(used>>y&1)) paths(s,y,used|1u<<y,len+1);
}
static int freeS[512],nf;
static int qhclosed(void){
  for(int s=0;s<N;s++){P7[s]=P6[s]=0;} for(int s=0;s<N;s++) paths(s,s,1u<<s,1);
  nf=0; int A=0;
  for(unsigned S=0;S<512;S++){ int ok=1; for(int v=0;v<N&&ok;v++) if((S>>v&1)&&(P7[v]&S)) ok=0;
    if(ok){ freeS[nf++]=S; int c=__builtin_popcount(S); if(c>A)A=c; } }
  if(A>AMAX) return 0;
  for(int i=0;i<nf;i++){ unsigned S=freeS[i],ps=0; for(int v=0;v<N;v++) if(S>>v&1) ps|=P6[v];
    for(int j=0;j<nf;j++){ unsigned T=freeS[j]; if(T&ps) continue; unsigned R=((1u<<N)-1)&~(S|T); int ind=1;
      for(int v=0;v<N&&ind;v++) if((R>>v&1)&&(adj[v]&R)) ind=0;
      if(ind) return 0; } }
  return 1;
}
static int degprune(void){
  int cur[N]={0},und[N]={0};
  for(int i=0;i<np;i++){ if(st[i]=='i'){cur[pa[i]]++;cur[pb[i]]++;} else if(st[i]=='u'){und[pa[i]]++;und[pb[i]]++;} }
  for(int i=0;i<N;i++) for(int j=i+1;j<N;j++) if(cur[i]+und[i]<cur[j]) return 1;
  return 0;
}
static void rec(int ne,int nu){
  nodes++;
  int newx[64],nx=0;
  for(int i=0;i<np;i++) if(st[i]=='u'){ int a=pa[i],b=pb[i];
    if(makesC8(a,b)){st[i]='x';newx[nx++]=i;forbC8++;} else if(dense(a,b)){st[i]='x';newx[nx++]=i;forbD++;} }
  int nu2=nu-nx;
  if(ne+nu2<E){ lcount++; goto out; }
  if(CB){ int cur[N]={0},und[N]={0},D[N];
    for(int i=0;i<np;i++){ if(st[i]=='i'){cur[pa[i]]++;cur[pb[i]]++;} else if(st[i]=='u'){und[pa[i]]++;und[pb[i]]++;} }
    int m=99,sum=0; for(int i=0;i<N;i++){ int d=cur[i]+und[i]; if(d<m)m=d; D[i]=m; sum+=m; }
    if(sum/2<E || 17+D[N-2]+D[N-1]<E){ lcount2++; goto out; }
    if(CB>1){ // prefix sets S=[0,b): e <= min(inc+und in S, U2(b)) + sum_{v>=b} D'(v)
      static const int U2[10]={0,0,1,3,6,10,15,17,20,23};
      for(int b=2;b<N;b++){ int in=0; for(int i=0;i<np;i++) if(pb[i]<b && st[i]!='x') in++;
        if(in>U2[b]) in=U2[b]; int t=in; for(int v=b;v<N;v++) t+=D[v]; if(t<E){ lcount3++; goto out; } } } }
  if(degprune()){ ldeg++; goto out; }
  if(ne>=QHMIN && qhclosed()){ lqh++; goto out; }
  { int i; for(i=0;i<np;i++) if(st[i]=='u') break;
    if(i==np){ surv++; printf("SURV"); for(int w=0;w<N;w++) printf(" %u",adj[w]); printf("\n"); }
    else { int a=pa[i],b=pb[i];
      st[i]='i'; adj[a]|=1u<<b; adj[b]|=1u<<a; rec(ne+1,nu2-1);
      adj[a]&=~(1u<<b); adj[b]&=~(1u<<a); st[i]='x'; rec(ne,nu2-1); st[i]='u'; } }
out:
  for(int j=0;j<nx;j++) st[newx[j]]='u';
}
int main(int argc,char**argv){
  E=atoi(argv[1]); AMAX=atoi(argv[2]); QHMIN=atoi(argv[3]); CB=getenv("CB")?atoi(getenv("CB")):0;
  np=0; int ORD=getenv("ORD")?atoi(getenv("ORD")):0;
  if(ORD==0){ for(int a=0;a<N;a++) for(int b=a+1;b<N;b++){pa[np]=a;pb[np]=b;st[np]='u';np++;} }
  else if(ORD==1){ for(int b=N-1;b>=0;b--) for(int a=b-1;a>=0;a--){pa[np]=a;pb[np]=b;st[np]='u';np++;} }
  else if(ORD==2){ for(int b=N-1;b>=0;b--) for(int a=0;a<b;a++){pa[np]=a;pb[np]=b;st[np]='u';np++;} }
  else { for(int b=1;b<N;b++) for(int a=0;a<b;a++){pa[np]=a;pb[np]=b;st[np]='u';np++;} }
  rec(0,np);
  printf("TOTAL count3 %ld count2 %ld nodes %ld surv %ld count %ld deg %ld qh %ld forbC8 %ld forbD %ld\n",lcount3,lcount2,nodes,surv,lcount,ldeg,lqh,forbC8,forbD);
}
