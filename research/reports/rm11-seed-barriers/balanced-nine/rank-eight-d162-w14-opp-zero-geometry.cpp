#include <cstdlib>
#include <cstdint>
#include <array>
#include <bit>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cassert>
#include <climits>
using namespace std;
using U=__uint128_t;
using Row=array<int,128>;
int chi(int x,int y){return 1-2*(popcount(unsigned(x&y))&1);}
int pc(U x){return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
int tz(U x){assert(x);return uint64_t(x)?countr_zero(uint64_t(x)):64+countr_zero(uint64_t(x>>64));}
void H(Row& a){for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){int b=a[x],c=a[x|d];a[x]=b+c;a[x|d]=b-c;}}
bool pal(int v){return v==12||v==-4||v==-20||v==-36;}
int rankq(Row p){
 for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(x&d)p[x]^=p[x^d];
 for(unsigned x=0;x<128;x++)if(popcount(x)>2&&p[x])return -1;
 int r=0,R[7]={};
 for(int i=0;i<7;i++){
  int x=0;for(int j=0;j<7;j++)if(j!=i)x|=p[(1<<i)^(1<<j)]<<j;
  for(int j=6;j>=0;j--)if(x>>j&1){if(R[j])x^=R[j];else{R[j]=x;r++;break;}}
 }
 return r;
}
int main(){
 vector<Row> quot1,quot2;
 for(int a=1;a<128;a++){
  Row q{};int j=0;for(int x=0;x<128;x++){int t=min(x,x^a);q[x]=(x==t?j++:q[t]);}
  assert(j==64);quot1.push_back(q);
  for(int b=a+1;b<128;b++)if((a^b)>b){
   Row q{};int j=0;
   for(int x=0;x<128;x++){int t=min({x,x^a,x^b,x^a^b});q[x]=(x==t?j++:q[t]);}
   assert(j==32);quot2.push_back(q);
  }
 }
 assert(quot1.size()==127&&quot2.size()==2667);
 int x[7],sg[7],k;long long results[2][65]={},reached[2]={};
 while(scanf("%d",&x[0])==1){
  for(int i=1;i<7;i++)if(scanf("%d",&x[i])!=1)return 1;
  for(int i=0;i<7;i++)if(scanf("%d",&sg[i])!=1)return 1;
  if(scanf("%d",&k)!=1)return 1;
  if(k)continue;
  Row a{};a[0]=1;for(int i=0;i<7;i++)a[1<<i]=1;
  for(int i=0;i<7;i++)a[x[i]]=sg[i];
  H(a);
  vector<int>Z;
  for(int x=0;x<128;x++){a[x]=(-a[x]+130)%3-1;if(!a[x])Z.push_back(x);}
  if(Z.size()!=44&&Z.size()!=50)continue;
  Row P=a;H(P);bool ok=true;
  for(int& t:P){if(!pal(2*t)&&!pal(-2*t))ok=false;t=!pal(2*t);}
  if(!ok||rankq(P)!=6)continue;
  int i=int(Z.size()==50);++reached[i];int mn=64;
  for(const auto& q:(i?quot2:quot1)){
    uint64_t mask=0;for(int x:Z)mask|=uint64_t(1)<<q[x];
    mn=min(mn,popcount(mask));
  }
  ++results[i][mn];
 }
 for(int i=0;i<2;i++){printf("weight=%d ranks=%lld\n",i?78:84,reached[i]);for(int y=0;y<=64;y++)if(results[i][y])printf("min=%d forms=%lld\n",y,results[i][y]);}
}
