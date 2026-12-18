#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <vector>
using namespace std;
using R=array<int,32>;
R a,A,nc,pcnt,nn,uN;
array<R,22> rem{};
array<unsigned,32> allow{};
vector<int> U,Z;
int k,jmax,r,L,slots,flag;
long long nodes,pairedNodes,rows;
int chi(int x,int y){return 1-2*(popcount(unsigned(x&y))&1);}
bool pal(int x){return x==12||x==-4||x==-20||x==-36;}
bool feasible(int at,int left,int pleft){
 int capacity=slots*(int(U.size())-at);
 if(left<0||left>capacity)return false;
 for(int y=0;y<L;y++){
  int z=rem[at][y],lo=nc[y]+max(0,left-capacity+z),hi=nc[y]+min(left,z)+pleft;
  if(!((allow[y]>>lo)&((1u<<(hi-lo+1))-1)))return false;
 }
 return true;
}
void output(){
 ++rows;
 for(int x=0;x<L;x++)printf("%d %d %d%c",uN[x],pcnt[x],nn[x],x==L-1?'\n':' ');
 if(rows%4096==0)fflush(stdout);
}
void choose(int at,int left,int xr){
 ++nodes;
 if(!feasible(at,left,0))return;
 if(at==int(U.size())){if(!left&&!xr)output();return;}
 int x=U[at],hi=min(slots,left),lo=max(0,left-slots*(int(U.size())-at-1));
 for(int j=lo;j<=hi;j++){
  uN[x]=j;
  for(int y=0;y<L;y++)nc[y]+=j*(a[x]*chi(x,y)<0);
  choose(at+1,left-j,xr^((j&1)?x:0));
  for(int y=0;y<L;y++)nc[y]-=j*(a[x]*chi(x,y)<0);
 }
 uN[x]=0;
}
void pairs(int at,int left,int xr){
 ++pairedNodes;
 if(!feasible(0,k-jmax,left))return;
 if(!left){choose(0,k-jmax,xr);return;}
 if(slots*(int(Z.size())-at)<left)return;
 for(int i=at;i<int(Z.size());i++){
  int x=Z[i];
  for(int p=0;p<=min(slots,left);p++)for(int n=0;n<=min(slots-p,left-p);n++)if(p+n){
   pcnt[x]=p;nn[x]=n;
   for(int y=0;y<L;y++)nc[y]+=chi(x,y)<0?p:n;
   pairs(i+1,left-p-n,xr^(((p+n)&1)?x:0));
   for(int y=0;y<L;y++)nc[y]-=chi(x,y)<0?p:n;
  }
  pcnt[x]=nn[x]=0;
 }
}
int main(int argc,char**argv){
 assert(argc>=9);
 r=atoi(argv[1]);k=atoi(argv[2]);jmax=atoi(argv[3]);flag=atoi(argv[4]);
 assert((r==4||r==5)&&k>=10&&k<=16&&k%2==0&&jmax>=0&&jmax<=17-k&&(flag==0||flag==1));
 L=1<<r;slots=128/L;int E=(argc-5)/2;
 assert(argc==5+2*E);
 for(int x=0;x<L;x++){
  int t=r+1-2*popcount(unsigned(x));
  for(int j=0;j<E;j++)t+=atoi(argv[5+E+j])*chi(x,atoi(argv[5+j]));
  a[x]=((r&1?-t:t)+130)%3-1;
  (a[x]?U:Z).push_back(x);
 }
 int h=(k-2)/2;
 for(int y=0;y<L;y++){
  for(int x=0;x<L;x++)A[y]+=slots*a[x]*chi(x,y);
  for(int n=h%2;n<=k;n+=2)if(pal((1-2*((1+h/2+n/2+flag)&1))*(2*A[y]-6*(k-2*n))))allow[y]|=1u<<n;
 }
 auto score=[](int x){
  int p=0;
  for(int y=0;y<L;y++)if(abs(A[y])>=24&&a[x]*chi(x,y)<0)++p;
  return p;
 };
 sort(U.begin(),U.end(),[&](int x,int y){return score(x)>score(y);});
 for(int i=int(U.size())-1;i>=0;i--){
  rem[i]=rem[i+1];
  for(int y=0;y<L;y++)rem[i][y]+=slots*(a[U[i]]*chi(U[i],y)<0);
 }
 pairs(0,jmax,0);
 fprintf(stderr,"k=%d j=%d pairNodes=%lld calls=%lld rows=%lld\n",k,jmax,pairedNodes,nodes,rows);
}
