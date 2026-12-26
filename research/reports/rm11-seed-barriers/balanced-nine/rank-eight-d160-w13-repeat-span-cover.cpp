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
array<int,78> parent,sz; array<unsigned,78> pairMasks;
int root(int x){while(x!=parent[x])x=parent[x];return x;}
map<array<int,8>,uint64_t> profiles; int repeatedRankMax=0, tripleRankMax=0;
uint64_t scanned=0,legal=0;
int D=4,wordCount; map<pair<uint64_t,uint64_t>,uint64_t> catalog;
void leaf(){
 ++scanned;
 array<unsigned,63> quads{};
 int nq=0; array<unsigned,13> B{};
 for(int u=1;u<wordCount;u++){
  unsigned found=0;
  for(int j=0;j<13;j++)if(popcount(unsigned(u&C[j]))&1)found|=1u<<j;
  int w=popcount(found);
  if(w<=2||w%2)return;
  if(w==4)quads[nq++]=found;
  if((u&(u-1))==0){
   for(unsigned j=bit_width(found);j-->0;)if(found>>j&1){
    if(B[j])found^=B[j];else{B[j]=found;break;}
   }
  }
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
 array<int,8> h{};
 for(int x:sz)if(x){assert(x<7);h[x]++;}
 int t=0,collisions=0;
 for(int j=1;j<7;j++){t+=j*h[j];collisions+=j*(j-1)/2*h[j];}
 assert(t==78&&collisions==3*nq);
 h[0]=nq;
 auto rankOf=[&](int minimum){
  array<unsigned,13> T{};int R=0;
  for(int i=0;i<78;i++)if(sz[i]>=minimum){
   auto x=pairMasks[i];
   for(unsigned j=bit_width(x);j-->0;)if(B[j]&&(x>>j&1))x^=B[j];
   for(unsigned j=bit_width(x);j-->0;)if(x>>j&1){
    if(T[j])x^=T[j];else{T[j]=x;R++;break;}
   }
  }
  return R;
 };
 h[7]=rankOf(2);
 repeatedRankMax=max(repeatedRankMax,h[7]);tripleRankMax=max(tripleRankMax,rankOf(3));
 if(h[7]==7 && accumulate(h.begin()+2,h.begin()+7,0)>=12){
  array<unsigned,13> T{},L{};
  unsigned id=1;uint64_t lo=0,hi=0;
  for(int i=0;i<78;i++)if(sz[i]>=2){
   auto x=pairMasks[i];
   for(unsigned j=bit_width(x);j-->0;)if(B[j]&&(x>>j&1))x^=B[j];
   unsigned y=0;
   for(unsigned j=bit_width(x);j-->0;)if(x>>j&1){
    if(T[j]){x^=T[j];y^=L[j];}
    else{T[j]=x;L[j]=id;y^=id;id*=2;break;}
   }
   assert(y&&y<128);
   if(y<64)lo|=uint64_t(1)<<y; else hi|=uint64_t(1)<<(y-64);
  }
  assert(id==128);
  catalog[{lo,hi}]++;
 }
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
 for(int i=0,k=0;i<13;i++)for(int j=i+1;j<13;j++){pairId[i][j]=k;pairMasks[k++]=(1u<<i)|(1u<<j);}
 for(int i=0;i<D;i++)C[i]=1<<i;
 gen(D,0,wordCount-1);
 int best2=0,best3=0;
 for(auto [h,n]:profiles){
  int d2=accumulate(h.begin()+2,h.begin()+7,0),d3=accumulate(h.begin()+3,h.begin()+7,0);
  best2=max(best2,d2);best3=max(best3,d3);
  for(int j=0;j<8;j++)printf("%s%d",j?",":"",h[j]);
  printf(" %llu\n",(unsigned long long)n);
 }
 printf("correction rank %d dimension %d sorted systematic tails %llu legal %llu histograms %zu max_two %d max_three %d\n",12-D,D,(unsigned long long)scanned,(unsigned long long)legal,profiles.size(),best2,best3);
 printf("maximum repeated span rank %d maximum triple span rank %d\n",repeatedRankMax,tripleRankMax);
 for(auto [b,n]:catalog)printf("subset %016llx %016llx %llu\n",(unsigned long long)b.first,(unsigned long long)b.second,(unsigned long long)n);
 printf("normalized distinct rank-seven high sets %zu\n",catalog.size());
}
