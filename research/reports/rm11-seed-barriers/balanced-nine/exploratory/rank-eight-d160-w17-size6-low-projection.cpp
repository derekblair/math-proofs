#include <array>
#include <bit>
#include <algorithm>
#include <vector>
#include <cassert>
#include <cstdio>
#include <cstdlib>
using namespace std;
using R=array<int,16>;
R a,A,negative,allowed;
array<R,12> rem;
vector<int>c,z;
array<int,11>x;
int paired,pairCoset,pairSign,r,L,cap;
long long nodes,leaf;
int chi(int x,int y){return 1-2*(popcount(unsigned(x&y))&1);}
bool pal(int v){return v==12||v==-4||v==-20||v==-36;}
void dfs(int at,int n){
 ++nodes;
 int slots=cap*(int(c.size())-at);
 if(n<0||n>slots)return;
 for(int y=0;y<L;y++){
  int z=rem[at][y];
  int lo=negative[y]+max(0,n-slots+z),hi=negative[y]+min(n,z);
  if(!((unsigned(allowed[y])>>lo)&((1u<<(hi-lo+1))-1)))return;
 }
 if(at==int(c.size())){
  ++leaf;
  printf("%d %d %d ",paired,pairCoset,pairSign);
  for(int i=0;i<int(c.size());i++)printf("%d%c",x[i],i==int(c.size())-1?'\n':' ');
  return;
 }
 for(int k=0;k<=min(cap,n);k++){
  x[at]=k;dfs(at+1,n-k);
  for(int y=0;y<L;y++)negative[y]+=a[c[at]]*chi(c[at],y)<0;
 }
 for(int y=0;y<L;y++)negative[y]-=(min(cap,n)+1)*(a[c[at]]*chi(c[at],y)<0);
}
int main(int argc,char**argv){
 assert(argc==4);r=atoi(argv[1]);assert(r==3||r==4);L=1<<r;cap=128/L;
 int a1=atoi(argv[2]),a2=atoi(argv[3]);
 for(int x=0;x<L;x++){
   int t=r+1-2*popcount(unsigned(x))+chi(a1,x)+(a2?chi(a2,x):0);
   a[x]=((r==3?-t:t)+130)%3-1;
   (a[x]?c:z).push_back(x);
 }
 assert(int(c.size())==(r==3?3:9));
 for(int y=0;y<L;y++){
  for(int x=0;x<L;x++)A[y]+=cap*a[x]*chi(x,y);
  for(int n=1;n<=16;n+=2)if(pal((1-2*((n/2)&1))*(2*A[y]-6*(16-2*n))))allowed[y]|=1<<n;
 }
 for(int at=int(c.size())-1;at>=0;at--)for(int y=0;y<L;y++)rem[at][y]=rem[at+1][y]+cap*(a[c[at]]*chi(c[at],y)<0);
 for(paired=(r==3?1:0);paired<=1;paired++)
 for(pairCoset=0;pairCoset<L;pairCoset++)if(paired?!a[pairCoset]:pairCoset==0)
 for(int f:{-1,1})if(paired||f==-1){
  pairSign=f;
  for(int y=0;y<L;y++)negative[y]=paired*(f*chi(pairCoset,y)<0);
  long long old=leaf;
  dfs(0,16-paired);
  fprintf(stderr,"paired=%d x=%d sign=%d placements=%lld\n",paired,pairCoset,pairSign,leaf-old);
 }
 fprintf(stderr,"nodes=%lld total=%lld\n",nodes,leaf);
}
