#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cassert>
#include <vector>
using namespace std;
using Row=array<int,128>;
using U=__uint128_t;
int chi(int x,int y){return 1-2*(popcount(unsigned(x&y))&1);}
int pc(U x){return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
void H(Row& a){for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){int b=a[x],c=a[x|d];a[x]=b+c;a[x|d]=b-c;}}
vector<array<U,8>> partitions;
vector<int> piv;
void gen(int from,U space){
 if(piv.size()==3){
  // Each reduced three-dimensional dual space gives its eight cosets.
  array<U,8> parts{};
  for(int x=0;x<128;x++){
   int y=0;for(int i=0;i<3;i++)if(chi(x,piv[i])<0)y|=1<<i;
   parts[y]|=U(1)<<x;
  }
  partitions.push_back(parts);
  return;
 }
 for(int x=from;x<128;x++){
  if(space>>x&1)continue;
  // Pick the least member in the new coset and an increasing chain
  // of pivot bits. Later pivots must eliminate all earlier pivots.
  int ix=31-countl_zero(unsigned(x));
  if(!piv.empty()&&ix<=31-countl_zero(unsigned(piv.back())))continue;
  bool ok=true;
  for(int y:piv)if(x>>(31-countl_zero(unsigned(y)))&1)ok=false;
  if(!ok)continue;
  U t=space;
  for(int y=0;y<128;y++)if(space>>y&1)t|=U(1)<<(x^y);
  piv.push_back(x);gen(x+1,t);piv.pop_back();
 }
}
int main(){
 gen(1,1);
 assert(partitions.size()==11811);
 int x[5],s[5],k;
 while(scanf("%d",&x[0])==1){
  for(int i=1;i<5;i++)assert(scanf("%d",&x[i])==1);
  for(int i=0;i<5;i++)assert(scanf("%d",&s[i])==1);
  assert(scanf("%d",&k)==1);
  Row v{};v[0]=1;for(int i=0;i<7;i++)v[1<<i]=1;
  for(int i=0;i<5;i++)v[x[i]]=s[i];
  H(v);
  U Z=0;for(int i=0;i<128;i++)if((-v[i]+130)%3-1==0)Z|=U(1)<<i;
  int weight=128-pc(Z),best=128;
  if(weight<=71)for(const auto& c:partitions){
    array<int,8>b{};for(int i=0;i<8;i++)b[i]=pc(c[i]&Z);
    sort(b.begin(),b.end());
    best=min(best,b[0]+b[1]+b[2]);
  }
  for(int i=0;i<5;i++)printf("%d ",x[i]);for(int i=0;i<5;i++)printf("%d ",s[i]);
  printf("k=%d w=%d outside=%d\n",k,weight,best);
 }
}
