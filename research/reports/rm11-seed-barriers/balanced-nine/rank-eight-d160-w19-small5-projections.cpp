#include <array>
#include <bit>
#include <algorithm>
#include <vector>
#include <cassert>
#include <cstdio>
using namespace std;
using R=array<int,16>;
R a,A,negative,allowed;
array<R,12> rem;
vector<int>c,z;
array<int,11>x;
int paired,pairCoset,pairSign;
long long nodes,leaf;
int chi(int x,int y){return 1-2*(popcount(unsigned(x&y))&1);}
bool pal(int v){return v==12||v==-4||v==-20||v==-36;}
void dfs(int at,int n){
 ++nodes;
 int slots=8*(11-at);
 if(n<0||n>slots)return;
 for(int y=0;y<16;y++){
  int z=rem[at][y];
  int lo=negative[y]+max(0,n-slots+z),hi=negative[y]+min(n,z);
  if(!((unsigned(allowed[y])>>lo)&((1u<<(hi-lo+1))-1)))return;
 }
 if(at==11){
  ++leaf;
  printf("%d %d %d ",paired,pairCoset,pairSign);
  for(int i=0;i<11;i++)printf("%d%c",x[i],i==10?'\n':' ');
  return;
 }
 for(int k=0;k<=min(8,n);k++){
  x[at]=k;dfs(at+1,n-k);
  for(int y=0;y<16;y++)negative[y]+=a[c[at]]*chi(c[at],y)<0;
 }
 for(int y=0;y<16;y++)negative[y]-=(min(8,n)+1)*(a[c[at]]*chi(c[at],y)<0);
}
int main(){
 for(int x=0;x<16;x++){
   a[x]=(5-2*popcount(unsigned(x))+130)%3-1;
   (a[x]?c:z).push_back(x);
 }
 assert(c.size()==11);
 for(int y=0;y<16;y++){
  for(int x=0;x<16;x++)A[y]+=8*a[x]*chi(x,y);
  for(int n=0;n<=18;n+=2)if(pal((1-2*((1+n/2)&1))*(2*A[y]-6*(18-2*n))))allowed[y]|=1<<n;
 }
 for(int at=10;at>=0;at--)for(int y=0;y<16;y++)rem[at][y]=rem[at+1][y]+8*(a[c[at]]*chi(c[at],y)<0);
 for(paired=0;paired<=1;paired++)
 for(pairCoset=0;pairCoset<16;pairCoset++)if(paired?!a[pairCoset]:pairCoset==0)
 for(int f:{-1,1})if(paired||f==-1){
  pairSign=f;
  for(int y=0;y<16;y++)negative[y]=paired*(f*chi(pairCoset,y)<0);
  long long old=leaf;
  dfs(0,18-paired);
  fprintf(stderr,"paired=%d x=%d sign=%d placements=%lld\n",paired,pairCoset,pairSign,leaf-old);
 }
 fprintf(stderr,"nodes=%lld total=%lld\n",nodes,leaf);
}
