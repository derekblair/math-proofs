// filter: connected bipartite graphs (graph6 on stdin), n<=32.
// Report graphs that: have a medico vertex, are not median, are K_{2,4}-free,
// and have NO convex K_{2,3} and NO convex Q3^-.  Also count stats.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint32_t U;
int n; U adj[32]; int d[32][32]; U I[32][32];
static int pc(U x){return __builtin_popcount(x);}
int parse(char*s){ int i,j,k=0,bit=0; n=s[0]-63; s++; memset(adj,0,sizeof adj);
  for(j=1;j<n;j++)for(i=0;i<j;i++){ int byte=k/6, b=5-(k%6); if((s[byte]-63)>>b&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; } return n;}
void apsp(){ for(int s=0;s<n;s++){ for(int t=0;t<n;t++)d[s][t]=-1; d[s][s]=0; U fr=1u<<s, seen=fr; int L=0;
  while(fr){ U nx=0; for(int v=0;v<n;v++) if(fr>>v&1) nx|=adj[v]; nx&=~seen; L++; for(int v=0;v<n;v++) if(nx>>v&1) d[s][v]=L; seen|=nx; fr=nx; } }
  for(int a=0;a<n;a++)for(int b=0;b<n;b++){U m=0; for(int w=0;w<n;w++) if(d[a][w]+d[w][b]==d[a][b]) m|=1u<<w; I[a][b]=m;} }
int medico(int mu){ for(int u=0;u<n;u++){ if(u==mu)continue; for(int v=u+1;v<n;v++){ if(v==mu)continue; if(pc(I[mu][u]&I[mu][v]&I[u][v])!=1) return 0;}} return 1;}
int convex(U S){ for(int a=0;a<n;a++) if(S>>a&1) for(int b=a+1;b<n;b++) if(S>>b&1) if(I[a][b]&~S) return 0; return 1;}
int induced_edges(U S){ int e=0; for(int a=0;a<n;a++) if(S>>a&1) e+=pc(adj[a]&S); return e/2;}
int convK23(){ for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){ U c=adj[a]&adj[b]; if(pc(c)<3)continue; if(adj[a]>>b&1) continue;
   for(int x=0;x<n;x++) if(c>>x&1) for(int y=x+1;y<n;y++) if(c>>y&1) for(int z=y+1;z<n;z++) if(c>>z&1){ U S=(1u<<a)|(1u<<b)|(1u<<x)|(1u<<y)|(1u<<z);
     if(induced_edges(S)==6 && convex(S)) return 1; } } return 0;}
int convQ3m(){ for(int t=0;t<n;t++){ U N=adj[t]; for(int x1=0;x1<n;x1++) if(N>>x1&1) for(int x2=x1+1;x2<n;x2++) if(N>>x2&1) for(int x3=x2+1;x3<n;x3++) if(N>>x3&1){
   U c12=adj[x1]&adj[x2]&~(1u<<t), c13=adj[x1]&adj[x3]&~(1u<<t), c23=adj[x2]&adj[x3]&~(1u<<t);
   for(int a=0;a<n;a++) if(c12>>a&1) for(int b=0;b<n;b++) if(c13>>b&1) for(int c=0;c<n;c++) if(c23>>c&1){
     if(a==b||a==c||b==c) continue; U S=(1u<<t)|(1u<<x1)|(1u<<x2)|(1u<<x3)|(1u<<a)|(1u<<b)|(1u<<c);
     if(pc(S)==7 && induced_edges(S)==9 && convex(S)) return 1; } } } return 0;}
int main(int argc,char**argv){ char buf[256]; long tot=0,km=0,nonmed=0,k24f=0,hit=0;
  while(fgets(buf,sizeof buf,stdin)){ buf[strcspn(buf,"\n")]=0; parse(buf); tot++; apsp();
    int cnt=0; for(int m=0;m<n;m++) cnt+=medico(m); if(!cnt) continue; km++; if(cnt==n) continue; nonmed++;
    int ok=1; for(int a=0;a<n&&ok;a++)for(int b=a+1;b<n;b++) if(pc(adj[a]&adj[b])>=4){ok=0;break;} if(!ok) continue; k24f++;
    {int k23=0; for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if(pc(adj[a]&adj[b])>=3) k23=1; if(k23) continue; hit++; printf("K23FREE %s medico=%d convQ=%d convK23=%d\n",buf,cnt,convQ3m(),convK23());}; fflush(stdout);} 
  fprintf(stderr,"tot %ld kmedian %ld nonmedian %ld k24free %ld CE %ld\n",tot,km,nonmed,k24f,hit); return 0;}
