#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
using A=array<int,6>;
struct Summary{
  uint64_t all=0, valid=0;
  map<A,uint64_t> cases;
};
array<array<pair<int,int>,3>,1024> edges;
array<int,1024> weight;
array<int,2048> pairId;
int even(int x){return x|(int(popcount(unsigned(x))&1)<<10);}
int parent(array<int,55>& p,int x){while(p[x]>=0)x=p[x];return x;}
Summary tally;
void hit(const vector<int>& basis){
 ++tally.all;
 int rel[8]={},n=1;
 for(int x:basis){for(int i=0;i<n;i++)rel[n+i]=rel[i]^x;n*=2;}
 int w4=0;
 for(int i=1;i<n;i++){if(weight[rel[i]]==2)return;w4+=weight[rel[i]]==4;}
 ++tally.valid;
 if(!w4){++tally.cases[{0,55,0,0,0,0}];return;}
 array<int,55> p;p.fill(-1);
 for(int i=1;i<n;i++)if(weight[rel[i]]==4)for(auto [a,b]:edges[rel[i]]){
  a=parent(p,a);b=parent(p,b);
  if(a!=b){p[a]+=p[b];p[b]=a;}
 }
 A v{};v[0]=w4;
 for(int y:p)if(y<0){assert(-y<=5);++v[-y];}
 int sum=0;for(int j=1;j<=5;j++)sum+=j*v[j];
 assert(sum==55);
 int c=0;for(int j=1;j<=5;j++)c+=j*(j-1)/2*v[j];
 assert(c==3*w4);
 ++tally.cases[v];
}
void rows(const vector<int>& piv,int pivMask,int i,vector<int>& basis){
 if(i==int(piv.size())){hit(basis);return;}
 const int lead=1<<piv[i];
 const int free=(lead-1)&~pivMask;
 for(int t=free;;t=(t-1)&free){basis.push_back(lead|t);rows(piv,pivMask,i+1,basis);basis.pop_back();if(!t)break;}
}
int main(){
 for(int x=0;x<1024;x++)weight[x]=popcount(unsigned(even(x)));
 int id=0;
 for(int i=0;i<11;i++)for(int j=i+1;j<11;j++)pairId[(1<<i)|(1<<j)]=id++;
 assert(id==55);
 for(int x=0;x<1024;x++)if(weight[x]==4){
  int z=even(x),low=z&-z,i=0;
  for(int t=z^low;t;t&=t-1){int p=low|(t&-t);edges[x][i++]={pairId[p],pairId[z^p]};}
  assert(i==3);
 }
 for(int dim:{2,3}){
  tally=Summary{};
  for(int mask=0;mask<1024;mask++)if(popcount(unsigned(mask))==dim){
   vector<int>P,B;for(int i=0;i<10;i++)if(mask>>i&1)P.push_back(i);
   rows(P,mask,0,B);
  }
  assert(tally.all==(dim==2?174251ULL:6347715ULL));
  printf("relation-dim=%d original-rank=%d all=%llu valid=%llu profiles=%zu\n",dim,10-dim,
       (unsigned long long)tally.all,(unsigned long long)tally.valid,tally.cases.size());
  int max3=0;
  for(auto [x,n]:tally.cases){
   printf("%d,%d,%d,%d,%d,%d %llu\n",x[0],x[1],x[2],x[3],x[4],x[5],(unsigned long long)n);
   max3=max(max3,x[3]+x[4]+x[5]);
  }
  printf("max three-or-more directions %d\n",max3);
 }
}
