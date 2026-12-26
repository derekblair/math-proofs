#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <set>
using namespace std;
using R=array<int,128>;
using U=__uint128_t;
using Q=uint64_t;
bool pal(int v){return v==12||v==-4||v==-20||v==-36;}
int chi(int x,int y){return (popcount(unsigned(x&y))&1)?-1:1;}
void H(R& a){for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){int b=a[x],c=a[x|d];a[x]=b+c;a[x|d]=b-c;}}
int rq(R a){
 for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(x&d)a[x]^=a[x^d];
 for(unsigned x=0;x<128;x++)if(popcount(x)>2&&a[x])return -1;
 int rank=0,B[7]={};
 for(int i=0;i<7;i++){
  int z=0;for(int j=0;j<7;j++)if(j!=i)z|=a[(1<<i)^(1<<j)]<<j;
  for(int j=6;j>=0;j--)if(z>>j&1){if(B[j])z^=B[j];else{B[j]=z;rank++;break;}}
 }
 return rank;
}
array<Q,64> neg{};
array<array<int,128>,128> quotient;
using S=array<unsigned char,65>;
S signature(Q a){
 S s{};int q=popcount(a);
 for(int y=1;y<64;y++)++s[abs(q-2*popcount(a&neg[y]))];
 return s;
}
array<set<S>,129> keys;
bool fits(Q occupied,int w){
 int need=w/2-popcount(occupied);
 if(need<0)return false;
 if(need>3)return true; // conservative cap: a surviving relaxation
 Q avail=~occupied;
 auto rec=[&](auto&& self,Q set,Q left,int n)->bool{
  if(!n)return keys[w].count(signature(set));
  for(;left;left&=left-1)if(self(self,set|(left&-left),left&(left-1),n-1))return true;
  return false;
 };
 return rec(rec,occupied,avail,need);
}
int geometry(const vector<int>& mark,int w,int p){
 int best=64;
 for(int d=1;d<128;d++){
  Q main=0,twice=0;
  for(int x:mark){
   Q bit=Q(1)<<quotient[d][x];
   twice|=main&bit;main|=bit;
  }
  best=min(best,popcount(main));
  if(fits(main,w))return 1;
  if(p)for(Q b=main&~twice;b;b&=b-1)
   if(fits(main^(b&-b),w))return 1;
 }
 return 0;
}
int main(){
 for(int y=0;y<64;y++)for(int x=0;x<64;x++)if(chi(x,y)<0)neg[y]|=Q(1)<<x;
 for(int d=1;d<128;d++){
  int t=bit_floor(unsigned(d));
  for(int x=0;x<128;x++){
   int y=(x&t)?x^d:x;
   quotient[d][x]=(y&(t-1))|((y&(127^(2*t-1)))>>1);
  }
 }
 for(auto a: {array<int,3>{6,1,58}, {4,-1,76},{5,-1,76},{2,1,82},{3,1,82}}){
  Q z=0;
  for(int x=0;x<64;x++)if((7-2*popcount(unsigned(x))+a[1]*chi(x,(1<<a[0])-1)+130)%3!=1)z|=Q(1)<<x;
  assert(2*popcount(z)==a[2]);keys[a[2]].insert(signature(z));
 }
 long long counts[2][129][5]={};
 int e[7],s[7],k;
 while(scanf("%d",&e[0])==1){
  for(int i=1;i<7;i++)assert(scanf("%d",&e[i])==1);
  for(int i=0;i<7;i++)assert(scanf("%d",&s[i])==1);
  assert(scanf("%d",&k)==1&&0<=k&&k<2);
  R a{};a[0]=1;for(int i=0;i<7;i++){a[1<<i]=1;a[e[i]]=s[i];}H(a);
  vector<int> Z;
  int xr=0;for(int x=0;x<128;x++){a[x]=(-a[x]+130)%3-1;if(!a[x])Z.push_back(x);else xr^=x;}
  int w=128-Z.size(),p=1-k,small=145-3*p-w;
  assert(small>=0&&small<129&&!keys[small].empty());++counts[k][w][0];
  if(k&&!a[xr])continue;
  R A=a;H(A);R q{};bool ok=true;
  for(int y=0;y<128;y++){
   int t=2*A[y]-(k?6*a[xr]*chi(xr,y):0);
   if(!pal(t)&&!pal(-t)){ok=false;break;}
   q[y]=!pal(t);
  }
  if(!ok)continue;
  ++counts[k][w][1];
  if(rq(q)!=6)continue;
  ++counts[k][w][2];
  for(int& t:q)t=1-2*t;H(q);
  if(k&&q[xr]&&q[xr]!=16*a[xr])continue;
  ++counts[k][w][3];
  if(k)Z.push_back(xr);
  if(!geometry(Z,small,p))continue;
  ++counts[k][w][4];
  for(int v:e)printf("%d ",v);for(int v:s)printf("%d ",v);
  printf("k=%d w=%d small=%d xor=%d\n",k,w,small,xr);fflush(stdout);
 }
 for(int k=0;k<2;k++)for(int w=0;w<129;w++)if(counts[k][w][0]){
  fprintf(stderr,"k=%d w=%d",k,w);
  for(long long v:counts[k][w])fprintf(stderr," %lld",v);
  fputc('\n',stderr);
 }
}
