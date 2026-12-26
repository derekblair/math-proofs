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
Row a,A;
int quota,paired,center;
array<long long,10> capacity{};
using R=array<int,128>;
array<int,128> ok;
array<int,64> positiveCount{},negativeCount{};
vector<int> Uloc,Zloc;
array<int,7> G;
vector<R> remains;
long long projectedCount,projectNodes,liftNodes,scalar,rank6,pins;
int minv[18][128],maxv[18][128];
struct L{U pos,neg;R count;};
vector<vector<L>> opt;
void result(U pos,U neg){
 ++scalar; Row q{};
 for(int y=0;y<128;y++){
  int t=0;
  for(U b=pos;b;b&=b-1)t+=chi(tz(b),y);
  for(U b=neg;b;b&=b-1)t-=chi(tz(b),y);
  int z=2*A[y]-6*t;
  assert(pal(z)||pal(-z));q[y]=!pal(z);
 }
 if(rankq(q)!=6)return;
 ++rank6;
 for(int& t:q)t=1-2*t;
 H(q);
 for(U b=pos;b;b&=b-1){int x=tz(b);if(q[x]!=16&&(q[x]||!a[x]))return;}
 for(U b=neg;b;b&=b-1){int x=tz(b);if(q[x]!=-16&&(q[x]||!a[x]))return;}
 ++pins;
 int up=0;
 for(int x=0;x<128;x++)if(!q[x]&&!a[x])++up;
 for(U b=pos|neg;b;b&=b-1){int x=tz(b);if(a[x]&&!q[x])--up;}
 for(int p=paired;p<=17-quota;p++)if(up>=2*quota+2*(center-103)/3+4*p)++capacity[p];
}
void lift(int at,U pos,U neg,R& now){
 ++liftNodes;
 for(int y=64;y<128;y++){
  int lo=now[y]+minv[at][y],d=maxv[at][y]-minv[at][y];
  if(!(unsigned(ok[y])>>lo & ((1u<<(d+1))-1)))return;
 }
 if(at==int(opt.size())){result(pos,neg);return;}
 for(const auto& v:opt[at]){
  for(int y=64;y<128;y++)now[y]+=v.count[y];
  lift(at+1,pos|v.pos,neg|v.neg,now);
  for(int y=64;y<128;y++)now[y]-=v.count[y];
 }
}
void options(){
 ++projectedCount;opt.clear();G.fill(0);
 for(int x=0;x<64;x++)if(positiveCount[x]+negativeCount[x]){
  int v=x|64;bool independent=false;
  for(int b=6;b>=0;b--)if(v>>b&1){
   if(G[b])v^=G[b];else{G[b]=v;independent=true;break;}
  }
  opt.push_back({});
  for(unsigned p=0;p<4;p++)if(popcount(p)==positiveCount[x])for(unsigned n=0;n<4;n++)if(!(p&n)&&popcount(n)==negativeCount[x]&&(!independent||((p|n)&1))){
   L e{};
   for(int j=0;j<2;j++)if((p|n)>>j&1){
    int t=x+64*j,g=(p>>j&1)?1:-1;
    (g==1?e.pos:e.neg)|=U(1)<<t;
    for(int y=64;y<128;y++)e.count[y]+=int(g*chi(t,y)<0);
   }
   opt.back().push_back(e);
  }
 }
 sort(opt.begin(),opt.end(),[](const auto& x,const auto& y){return x.size()<y.size();});
 int size=opt.size();assert(size<18);
 for(int y=64;y<128;y++)minv[size][y]=maxv[size][y]=0;
 for(int i=size-1;i>=0;i--)for(int y=64;y<128;y++){
  int lo=2,hi=0;
  for(const auto& v:opt[i]){lo=min(lo,v.count[y]);hi=max(hi,v.count[y]);}
  minv[i][y]=minv[i+1][y]+lo;maxv[i][y]=maxv[i+1][y]+hi;
 }
 R zero{};lift(0,0,0,zero);
}
void project(int at,int left,R& now){
 ++projectNodes;
 int u=2*(int(Uloc.size())-at);
 if(left<0||left>u)return;
 for(int y=0;y<64;y++){
  int neg=remains[at][y],lo=now[y]+max(0,left-u+neg),hi=now[y]+min(left,neg);
  if(!(unsigned(ok[y])>>lo & ((1u<<(hi-lo+1))-1)))return;
 }
 if(at==int(Uloc.size())){options();return;}
 int x=Uloc[at],g=a[x];int& mult=g==1?positiveCount[x]:negativeCount[x];
 for(int k=0;k<=2&&k<=left;k++){
  mult=k;project(at+1,left-k,now);
  for(int y=0;y<64;y++)now[y]+=int(g*chi(x,y)<0);
 }
 mult=0;for(int y=0;y<64;y++)now[y]-=(min(2,left)+1)*int(g*chi(x,y)<0);
}
void choosePairs(int from,int left,R& now){
 const int unpaired=quota-paired;
 const int all=2*int(Uloc.size());
 for(int y=0;y<64;y++){
  int neg=remains[0][y],lo=now[y]+max(0,unpaired-all+neg),hi=now[y]+min(unpaired,neg)+left;
  if(!(unsigned(ok[y])>>lo&((1u<<(hi-lo+1))-1)))return;
 }
 if(!left){project(0,quota-paired,now);return;}
 for(int i=from;i<int(Zloc.size());i++){
  int x=Zloc[i];
  for(int p=0;p<=left&&p<=2;p++)for(int n=0;n<=left-p&&n<=2-p;n++)if(p+n){
   positiveCount[x]=p;negativeCount[x]=n;
   for(int y=0;y<64;y++)now[y]+=chi(x,y)<0?p:n;
   choosePairs(i+1,left-p-n,now);
   for(int y=0;y<64;y++)now[y]-=chi(x,y)<0?p:n;
  }
  positiveCount[x]=negativeCount[x]=0;
 }
}
int main(int argc,char**argv){
 assert(argc==6);quota=atoi(argv[1]);paired=atoi(argv[2]);
 assert((quota==8||quota==10)&&paired>=0&&paired<=min(quota,17-quota));
 for(int x=0;x<128;x++){
  int t=7-2*popcount(unsigned(x&63))+(atoi(argv[3])?atoi(argv[5])*chi(x,(1<<atoi(argv[3]))-1):0);a[x]=(t+130)%3-1;
  if(x<64)(a[x]?Uloc:Zloc).push_back(x);
 }
 center=atoi(argv[4]);assert(2*int(Uloc.size())==center);A=a;H(A);
 int h=(quota-2)/2;
 for(int y=0;y<128;y++)for(int n=(h%2)^int(y<64);n<=quota;n+=2){
  int z=2*A[y]-6*(quota-2*n);
  if(pal(z)||pal(-z))ok[y]|=1<<n;
 }
 sort(Uloc.begin(),Uloc.end(),[](int x,int z){
  auto score=[](int x){int n=0;for(int y=0;y<64;y++)if(abs(A[y])>=24&&a[x]*chi(x,y)<0)++n;return n;};
  return score(x)!=score(z)?score(x)>score(z):x<z;
 });
 remains.resize(Uloc.size()+1);
 for(int i=int(Uloc.size())-1;i>=0;i--){remains[i]=remains[i+1];for(int y=0;y<64;y++)remains[i][y ]+=2*(a[Uloc[i]]*chi(Uloc[i],y)<0);}
 R zero{};choosePairs(0,paired,zero);
 printf("k=%d paired=%d projectNodes=%lld projected=%lld liftNodes=%lld scalar=%lld rank=%lld pins=%lld\n",quota,paired,projectNodes,projectedCount,liftNodes,scalar,rank6,pins);
 for(int p=paired;p<=17-quota;p++)printf("p=%d capacity=%lld\n",p,capacity[p]);
}
