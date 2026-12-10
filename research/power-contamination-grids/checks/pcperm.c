#include <stdio.h>
#include <string.h>
#include <stdlib.h>
int n,m; char G[40][40];
static int in(int i,int j){return i>=0&&j>=0&&i<n&&j<m&&G[i][j];}
int rules[8][4]={{-1,-1,1,1},{1,-1,-1,1},{-1,0,1,0},{0,-1,0,1},{0,-1,-1,0},{0,-1,1,0},{1,0,0,1},{-1,0,0,1}};
int full(){ int ch=1,cnt=0; for(int i=0;i<n;i++)for(int j=0;j<m;j++)cnt+=G[i][j];
 while(ch){ch=0; for(int i=0;i<n;i++)for(int j=0;j<m;j++) if(!G[i][j]) for(int r=0;r<8;r++) if(in(i+rules[r][0],j+rules[r][1])&&in(i+rules[r][2],j+rules[r][3])){G[i][j]=1;cnt++;ch=1;break;}}
 return cnt==n*m;}
int p[20],K; long long good,mism;
int sep(){ /* avoid 2413 and 3142 */
 for(int a=0;a<K;a++)for(int b=a+1;b<K;b++)for(int c=b+1;c<K;c++)for(int d=c+1;d<K;d++){
  int A=p[a],B=p[b],C=p[c],D=p[d];
  if(C<A&&A<D&&D<B) return 0; /* 2413: c<a<d<b */
  if(B<D&&D<A&&A<C) return 0; /* 3142: b<d<a<c */ }
 return 1;}
void rec(int d,int used){ if(d==K){ memset(G,0,sizeof G); for(int j=0;j<K;j++)G[2*p[j]][2*j]=1; int f=full(); good+=f; if(f!=sep())mism++; return;}
 for(int v=0;v<K;v++) if(!(used>>v&1)){p[d]=v;rec(d+1,used|1<<v);} }
int main(int c,char**v){ for(K=1;K<=atoi(v[1]);K++){ n=m=2*K-1; good=mism=0; rec(0,0); printf("k=%d full=%lld mismatch=%lld\n",K-1,good,mism); fflush(stdout);} }
