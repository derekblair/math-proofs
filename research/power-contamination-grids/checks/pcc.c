#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,m; char G[32][32];
static int in(int i,int j){return i>=0&&j>=0&&i<n&&j<m&&G[i][j];}
int rules[8][4]={{-1,-1,1,1},{1,-1,-1,1},{-1,0,1,0},{0,-1,0,1},{0,-1,-1,0},{0,-1,1,0},{1,0,0,1},{-1,0,0,1}};
int full(){ int ch=1,cnt=0; for(int i=0;i<n;i++)for(int j=0;j<m;j++)cnt+=G[i][j];
 while(ch){ch=0; for(int i=0;i<n;i++)for(int j=0;j<m;j++) if(!G[i][j]) for(int r=0;r<8;r++) if(in(i+rules[r][0],j+rules[r][1])&&in(i+rules[r][2],j+rules[r][3])){G[i][j]=1;cnt++;ch=1;break;}}
 return cnt==n*m;}
int N,K,idx[40]; long long cnt; int okshape; long long bad;
void rec(int start,int d){ if(d==K){ memset(G,0,sizeof G); for(int t=0;t<K;t++)G[idx[t]/m][idx[t]%m]=1;
   if(full()){cnt++; if(n==m && n%2){ /* check Lemma5 structure: one per even row/col (0-idx), none odd */
     int rc[32]={0},cc[32]={0}; for(int t=0;t<K;t++){rc[idx[t]/m]++;cc[idx[t]%m]++;}
     for(int i=0;i<n;i++) if((i%2==0&&(rc[i]!=1||cc[i]!=1))||(i%2==1&&(rc[i]||cc[i]))) bad++; }}
   return;}
 for(int x=start;x<N;x++){idx[d]=x;rec(x+1,d+1);} }
int main(int c,char**v){ n=atoi(v[1]); m=atoi(v[2]); N=n*m;
 for(K=1;K<=N;K++){cnt=0;bad=0;rec(0,0); if(cnt){printf("%dx%d gamma=%d count=%lld lemma5viol=%lld\n",n,m,K,cnt,bad);return 0;}} }
