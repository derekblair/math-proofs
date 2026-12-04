#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
using namespace std;
array<int,13> C;
array<array<int,13>,13> pairId;
array<int,78> parent,sz;
int root(int x){while(x!=parent[x])x=parent[x];return x;}
map<array<int,7>,uint64_t> profiles;
uint64_t scanned=0,legal=0;
int D=4,wordCount;
void leaf(){
 ++scanned;
 array<unsigned,63> quads{};
 int nq=0;
 for(int u=1;u<wordCount;u++){
  unsigned found=0;
  for(int j=0;j<13;j++)if(popcount(unsigned(u&C[j]))&1)found|=1u<<j;
  int w=popcount(found);
  if(w<=2||w%2)return;
  if(w==4)quads[nq++]=found;
 }
 ++legal;
 iota(parent.begin(),parent.end(),0);
 for(int i=0;i<nq;i++){
  unsigned q=quads[i];
  int a=countr_zero(q);q&=q-1;int b=countr_zero(q);q&=q-1;int c=countr_zero(q);q&=q-1;int d=countr_zero(q);
  auto join=[](int i,int j){parent[root(i)]=root(j);};
  join(pairId[a][b],pairId[c][d]);join(pairId[a][c],pairId[b][d]);join(pairId[a][d],pairId[b][c]);
 }
 sz.fill(0);
 for(int i=0;i<78;i++)++sz[root(i)];
 array<int,7> h{};
 for(int x:sz)if(x){assert(x<7);h[x]++;}
 int t=0,collisions=0;
 for(int j=1;j<7;j++){t+=j*h[j];collisions+=j*(j-1)/2*h[j];}
 assert(t==78&&collisions==3*nq);
 h[0]=nq;
 ++profiles[h];
}
void gen(int at,int lo,int xr){
 if(at==12){
  if(xr>=lo&&xr<wordCount){C[at]=xr;leaf();}
  return;
 }
 for(int a=lo;a<wordCount;a++){C[at]=a;gen(at+1,a,xr^a);}
}
int main(int argc,char**argv){
 if(argc>1) D=atoi(argv[1]);
 assert(D>=3&&D<=6);
 wordCount=1<<D;
 for(int i=0,k=0;i<13;i++)for(int j=i+1;j<13;j++)pairId[i][j]=k++;
 for(int i=0;i<D;i++)C[i]=1<<i;
 gen(D,0,wordCount-1);
 int best2=0,best3=0;
 for(auto [h,n]:profiles){
  int d2=accumulate(h.begin()+2,h.end(),0),d3=accumulate(h.begin()+3,h.end(),0);
  best2=max(best2,d2);best3=max(best3,d3);
  for(int j=0;j<7;j++)printf("%s%d",j?",":"",h[j]);
  printf(" %llu\n",(unsigned long long)n);
 }
 printf("correction rank %d dimension %d sorted systematic tails %llu legal %llu histograms %zu max_two %d max_three %d\n",12-D,D,(unsigned long long)scanned,(unsigned long long)legal,profiles.size(),best2,best3);
}
