#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <set>
#include <vector>
using namespace std;
using U=__uint128_t;
using Row=array<int,32>;
int chi(int x,int y){return 1-2*(popcount(unsigned(x&y))&1);}
Row a;
struct Map{Row x,sg;};
vector<Map> G;
array<int,15> flip,plusCount,minusCount;
U transform(U z,const Map& M){
 U s=0;
 for(int x=0;x<32;x++){
  int t=(z>>(4*x))&15;
  if(!a[x]&&M.sg[x]<0)t=flip[t];
  s|=U(t)<<(4*M.x[x]);
 }
 return s;
}
int main(){
 for(int x=0;x<32;x++)a[x]=(-(6-2*popcount(unsigned(x)))+130)%3-1;
 for(int n=0;n<=4;n++)for(int p=0;p<=n;p++){
  int u=n*(n+1)/2+p;flip[u]=n*(n+1)/2+n-p;plusCount[u]=p;minusCount[u]=n-p;
 }
 array<int,6> b{0,1,2,4,8,16};
 do{
  Map M{};int t=b[0];
  for(int x=0;x<32;x++){
   for(int j=0;j<5;j++)if(chi(x,b[1+j]^t)<0)M.x[x]|=1<<j;
   M.sg[x]=chi(x,t);
   assert(a[x]==M.sg[x]*a[M.x[x]]);
  }
  G.push_back(M);
 }while(next_permutation(b.begin(),b.end()));
 assert(G.size()==720);
 set<U> S;
 int cnt,p,n;
 while(scanf("%d%d%d",&cnt,&p,&n)==3){
  U s=0;
  for(int x=0;x<32;x++){
   if(x)assert(scanf("%d%d%d",&cnt,&p,&n)==3);
   assert(cnt>=0&&p+n>=0&&cnt+p+n<=4);
   if(a[x])assert(p==0&&n==0);else assert(cnt==0);
   int j=a[x]?cnt:(p+n)*(p+n+1)/2+p;
   s|=U(j)<<(4*x);
  }
  assert(S.insert(s).second);
 }
 const auto original=S;
 int reps=0;
 while(!S.empty()){
  U s=*S.begin();
  for(const auto& g:G){const U t=transform(s,g); assert(original.count(t));S.erase(t);}
  ++reps;
  for(int x=0;x<32;x++){
   int j=(s>>(4*x))&15;
   if(a[x])printf("%d 0 0",j);
   else printf("0 %d %d",plusCount[j],minusCount[j]);
   putchar(x==31?'\n':' ');
  }
 }
 fprintf(stderr,"%zu vectors into %d exact signed-affine orbits\n",original.size(),reps);
}
