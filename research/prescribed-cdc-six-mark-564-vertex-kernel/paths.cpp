#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <queue>
#include <utility>
#include <vector>
using namespace std;
using Grid = array<array<int,6>,6>;
// An undirected unit edge starts with one residual unit each way.
// Augmenting adds available cancellation capacity in the other direction.
int maxflow(Grid capacity, int root, int target){
 int f=0;
 while(f<3){
  array<int,6> prev;prev.fill(-1);prev[root]=root;
  queue<int> q;q.push(root);
  while(!q.empty()){
   int x=q.front();q.pop();
   for(int y=0;y<6;++y) if(capacity[x][y]>0&&prev[y]<0){prev[y]=x;q.push(y);}
  }
  if(prev[target]<0)break;
  for(int y=target;y!=root;y=prev[y]){--capacity[prev[y]][y];++capacity[y][prev[y]];}
  ++f;
 }
 return f;
}
int main(int argc,char**){
 vector<pair<int,int>> p;
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)p.emplace_back(a,b);
 array<int,11> count{}, bbest{}, maxv{};
 for(unsigned mask=0;mask<(1u<<15);++mask){
  int m=popcount(mask);if(m<2||m>10)continue;
  Grid capacity{};array<int,6> d{},carry{};
  for(int k=0;k<15;k++)if(mask&(1u<<k)){
   auto [a,b]=p[k];
   capacity[a][b]=capacity[b][a]=1;++d[a];++d[b];
  }
  for(auto [a,b]:p){int f=maxflow(capacity,a,b);carry[a]+=f?3-f:(d[b]?2:3);carry[b]+=f?3-f:(d[a]?2:3);}
  int B=0;for(int a=0;a<6;a++) B+=max(4-d[a],carry[a]);
  B=min(B,70);
  int shafts=2*m-3, inner=2*m-2;
  int physical=2*(inner+9*shafts+6*(B/4)+2*B)+2;
  if(argc>1)printf("%u %d %d %d\n",mask,m,B,physical);
  ++count[m];if(physical>maxv[m]){maxv[m]=physical;bbest[m]=B;}
 }
 for(int m=2;m<=10;m++)printf("%d %d %d %d\n",m,count[m],bbest[m],maxv[m]);
}
