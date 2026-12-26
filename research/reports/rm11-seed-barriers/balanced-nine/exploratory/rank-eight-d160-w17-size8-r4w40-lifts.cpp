#include <cstdlib>
#include <string_view>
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
int quota,paired,ww,rd,N0,liftSize,extra;
array<long long,4> budget,means;
using R=array<int,128>;
array<int,128> ok;
array<int,64> positiveCount{},negativeCount{};
array<int,7> G;
long long projectedCount,projectNodes,liftNodes,scalar,rank6,pins;
int minv[18][128],maxv[18][128];
struct L{U pos,neg;R count;int xr;};
vector<array<int,256>> perms;
array<int,18> xors;
Row proj;
uint32_t affineMask[16][2];
unsigned phaseCount[2]; // allowed outside-hull counts by phase bit
vector<vector<L>> opt;
void result(U pos,U neg){
 ++scalar; Row q{},trow{};
 for(U b=pos;b;b&=b-1)trow[tz(b)]=1;
 for(U b=neg;b;b&=b-1)trow[tz(b)]=-1;
 H(trow);
 for(int y=0;y<128;y++){
  int z=2*A[y]-6*trow[y];
  assert(pal(z)||pal(-z));q[y]=!pal(z);
  int n=(quota-trow[y])/2,h=(quota-2)/2;
  assert(n%2==h%2&&q[y]==((1+h/2+n/2)&1));
 }
 if(rankq(q)!=6)return;
 ++rank6;
 for(int& t:q)t=1-2*t;
 
 H(q);
 for(U b=pos;b;b&=b-1){int x=tz(b);if(q[x]!=16&&(q[x]||!a[x]))return;}
 for(U b=neg;b;b&=b-1){int x=tz(b);if(q[x]!=-16&&(q[x]||!a[x]))return;}
 ++pins;
 int up=0;for(int x=0;x<128;x++)if(!q[x]&&!a[x])++up;
 for(U b=pos|neg;b;b&=b-1)if(a[tz(b)]&&!q[tz(b)])--up;
 vector<int>C;
 for(U b=pos|neg;b;b&=b-1)if(a[tz(b)])C.push_back(tz(b));
 if(true){
    printf("pin j=%d up=%d positive=",paired,up);
    for(U b=pos;b;b&=b-1)printf("%d,",tz(b));
    printf(" negative=");for(U b=neg;b;b&=b-1)printf("%d,",tz(b));
    puts("");fflush(stdout);
 }
}
void lift(int at,U pos,U neg,R& now,int xr){
 ++liftNodes;
 if(!(xors[at]>>xr&1))return;

 for(int offset=N0;offset<128;offset+=N0){
  uint32_t affine=~0u;
  for(int x=0;x<N0;x++){
   const int y=offset+x;
   const int lo=now[y]+minv[at][y],d=maxv[at][y]-minv[at][y];
   unsigned possible=((1u<<(d+1))-1)<<lo;
   const bool zero=(possible&phaseCount[0])!=0,one=(possible&phaseCount[1])!=0;
   if(!zero&&!one)return;
   if(zero!=one){
    affine&=affineMask[x][int(one)^proj[x]];
    if(!affine)return;
   }
  }
 }
 if(at==int(opt.size())){result(pos,neg);return;}
 for(const auto& v:opt[at]){
  for(int y=N0;y<128;y++)now[y]+=v.count[y];
  lift(at+1,pos|v.pos,neg|v.neg,now,xr^v.xr);
  for(int y=N0;y<128;y++)now[y]-=v.count[y];
 }
}
void options(){
 ++projectedCount;opt.clear();G.fill(0);
 for(int x=0;x<N0;x++)if(positiveCount[x]+negativeCount[x]){
  int v=x|N0;bool independent=false;
  for(int b=rd;b>=0;b--)if(v>>b&1){
   if(G[b])v^=G[b];else{G[b]=v;independent=true;break;}
  }
  opt.push_back({});
  for(unsigned p=0;p<(1u<<liftSize);p++)if(popcount(p)==positiveCount[x])for(unsigned n=0;n<(1u<<liftSize);n++)if(!(p&n)&&popcount(n)==negativeCount[x]&&(!independent||((p|n)&1))){
   L e{};
   for(int j=0;j<liftSize;j++)if((p|n)>>j&1){
    e.xr^=j;
    int t=x+N0*j,g=(p>>j&1)?1:-1;
    (g==1?e.pos:e.neg)|=U(1)<<t;
    for(int y=N0;y<128;y++)e.count[y]+=int(g*chi(t,y)<0);
   }
   opt.back().push_back(e);
  }
 }
 sort(opt.begin(),opt.end(),[](const auto& x,const auto& y){return x.size()<y.size();});

 // Fix one quotient coset under the full period-linear group. This
 // preserves every affine-shear anchor restriction (position zero).
 auto& choices=opt.back();
 choices.erase(remove_if(choices.begin(),choices.end(),[](const L& v){
   int x=0; int p=0,n=0;
   for(int j=0;j<8;j++){
    x|=int(bool(v.pos&(U(65535)<<(16*j))))<<j;
    n|=int(bool(v.neg&(U(65535)<<(16*j))))<<j;
   }
   p=x;
   for(const auto& g:perms)if((g[p]*256+g[n])<(p*256+n))return true;
   return false;
 }),choices.end());
 // Put the orbit representative first, so its large original domain
 // does not delay enforcing its Fourier consequences.
 rotate(opt.begin(),prev(opt.end()),opt.end());
 int size=opt.size();assert(size<18);
 for(int y=N0;y<128;y++)minv[size][y]=maxv[size][y]=0;
 for(int i=size-1;i>=0;i--)for(int y=N0;y<128;y++){
  int lo=liftSize,hi=0;
  for(const auto& v:opt[i]){lo=min(lo,v.count[y]);hi=max(hi,v.count[y]);}
  minv[i][y]=minv[i+1][y]+lo;maxv[i][y]=maxv[i+1][y]+hi;
 }
 xors[size]=1;
 for(int i=size-1;i>=0;i--){
  xors[i]=0;
  for(const auto& v:opt[i])for(int t=0;t<liftSize;t++)if(xors[i+1]>>t&1)xors[i]|=1<<(t^v.xr);
 }
 R zero{};lift(0,0,0,zero,0);
}

int main(int argc,char** argv){
 assert(argc==3);
 quota=atoi(argv[1]);int expected=atoi(argv[2]);
 assert(quota==14||quota==16);
 rd=4;N0=16;liftSize=8;ww=40;extra=0;
 for(int x=0;x<128;x++)a[x]=((5-2*popcount(unsigned(x&15))+chi(x,3)+chi(x,5)+chi(x,9))+130)%3-1;
 assert(count_if(a.begin(),a.end(),[](int t){return t!=0;})==ww);
 A=a;H(A);
 for(int b=1;b<8;b++)for(int c=1;c<8;c++)if(c!=b)
 for(int d=1;d<8;d++)if(d!=b&&d!=c&&d!=(b^c)){
   array<int,8> g{};
   for(int x=0;x<8;x++)g[x]=((x&1)?b:0)^((x&2)?c:0)^((x&4)?d:0);
   array<int,256> mask{};
   for(int x=0;x<256;x++)for(int j=0;j<8;j++)if(x>>j&1)mask[x]|=1<<g[j];
   perms.push_back(mask);
 }
 assert(perms.size()==168);
 for(int x=0;x<16;x++)for(int aff=0;aff<32;aff++)
  affineMask[x][(chi(x,aff&15)<0)^(aff>>4)]|=1u<<aff;
 for(int n=0;n<=quota;n++){
  int z=-6*(quota-2*n);
  if(pal(z)||pal(-z))phaseCount[!pal(z)]|=1u<<n;
 }
 for(int y=N0;y<128;y++){
  assert(!A[y]);
  for(int n=0;n<=quota;n++)if(abs(quota-2*n)==2||abs(quota-2*n)==6)ok[y]|=1<<n;
 }
 while(true){
  int first;if(scanf("%d",&first)!=1)break;
  paired=0;
  for(int x=0;x<N0;x++){
   int u,p,n;
   if(!x)u=first;else assert(scanf("%d",&u)==1);
   assert(scanf("%d%d",&p,&n)==2);
   assert(u>=0&&u<=liftSize&&p>=0&&n>=0&&p+n<=liftSize&&(a[x]?!(p+n):!u));
   positiveCount[x]=p+(a[x]>0?u:0);negativeCount[x]=n+(a[x]<0?u:0);paired+=p+n;
  }
  assert(paired<=17-quota);
  Row trial{};int total=0,xr=0;
  for(int x=0;x<N0;x++){
   int p=positiveCount[x],n=negativeCount[x];
   trial[x]=p-n;total+=p+n; if((p+n)&1)xr^=x;
  }
  assert(total==quota);
  if(xr){++projectedCount;continue;}
  H(trial);
  for(int y=0;y<N0;y++){
   int z=2*A[y]-6*trial[y];
   assert(pal(z)||pal(-z));proj[y]=!pal(z);
  }
  options();
  printf("processed=%lld scalar=%lld rank6=%lld pins=%lld\n",projectedCount,scalar,rank6,pins);fflush(stdout);
 }
 assert(projectedCount==expected);
 printf("r=%d k=%d extra=%d rows=%lld nodes=%lld scalar=%lld rank6=%lld pins=%lld budget=%lld,%lld,%lld,%lld residual=%lld,%lld,%lld,%lld\n",
     rd,quota,extra,projectedCount,liftNodes,scalar,rank6,pins,budget[0],budget[1],budget[2],budget[3],means[0],means[1],means[2],means[3]);
}
