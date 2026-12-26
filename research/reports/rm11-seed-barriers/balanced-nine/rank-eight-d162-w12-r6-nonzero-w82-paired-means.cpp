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
int quota,paired;
const int m=17;
long long budgets[3]={},means[3]={};
array<long long,129> hist;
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
bool meanScreen(const Row& sig,const Row& W,const vector<int>& X,int up,int p){
 int j=0;
 while(j<128&&(!W[j]==!W[0]))++j;
 assert(j<128);
 vector<int>Z,P;
 Row root{}, outphase{};
 for(int x=0;x<128;x++){
  outphase[x]=sig[x]*chi(x,j);
  if(W[x])continue;
  assert(abs(W[x^j])==16);
  if(!a[x]){Z.push_back(x);root[x]=W[x^j]/16;}
  else if(find(X.begin(),X.end(),x)!=X.end())root[x]=-W[x^j]/16;
  else P.push_back(x);
 }
 H(root);
 int radical=0;
 for(int r=1;r<128;r++){
  bool flat=true;
  for(int x=0;x<128;x++)if(bool(W[x])!=(bool(W[0])^(chi(x,r)<0))){flat=false;break;}
  if(flat){radical=r;break;}
 }
 assert(radical);
 vector<int> ys;for(int y=0;y<128;y++)if(y<(y^radical))ys.push_back(y);
 std::sort(ys.begin(),ys.end(),[&](int x,int y){
  return std::abs(root[x]*outphase[x]+6)>std::abs(root[y]*outphase[y]+6);
 });
 vector<int>mod;
 int unavailable=-1;
 auto leaf=[&](){
  int lo=0,hi=0;
  for(int y:ys){
   int z=root[y];
   if(unavailable>=0)z-=(W[unavailable^j]/16)*chi(unavailable,y);
   for(int x:mod)z-=2*(W[x^j]/16)*chi(x,y);
   int mu=z*outphase[y];
   if(mu>6||mu<-18||(6-mu)%4)return false;
   // Minimal/maximal number of nonzero mod-3 entries in a
   // pair, given only its signed mean.
   switch(mu){
    case 6:case -18: break;
    case 2:case -14: ++lo;++hi;break;
    case -2:case -10: ++lo;hi+=2;break;
    case -6: hi+=2;break;
   }
   if(lo>m)return false;
  }
  return hi>=m;
 };
 auto zrec=[&](auto&& self,int at,int k)->bool{
  if(!k)return leaf();
  for(int i=at;i+k<=int(Z.size());i++){
   if(Z[i]==unavailable)continue;
   mod.push_back(Z[i]);
   bool ok=self(self,i+1,k-1);
   mod.pop_back();
   if(ok)return true;
  }
  return false;
 };
 auto prec=[&](auto&& self,int at,int k,int f)->bool{
  if(!k)return zrec(zrec,0,f);
  for(int i=at;i+k<=int(P.size());i++){
   mod.push_back(P[i]);
   bool ok=self(self,i+1,k-1,f);
   mod.pop_back();
   if(ok)return true;
  }
  return false;
 };
 int need=18+4*p;
 int left=2-p;
 if(up<need)return false;
 if(!((up-need)&1))for(int nr=0;nr<=left&&nr<=(up-need)/2;nr++)
  if(prec(prec,0,nr,(up-need)/2-nr))return true;
 if(p==2&&up>need&&((up-need)&1))for(int x:Z){
  unavailable=x;
  if(zrec(zrec,0,(up-need-1)/2))return true;
 }
 return false;
}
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
 const Row sigma=q;
 H(q);
 for(U b=pos;b;b&=b-1){int x=tz(b);if(q[x]!=16&&(q[x]||!a[x]))return;}
 for(U b=neg;b;b&=b-1){int x=tz(b);if(q[x]!=-16&&(q[x]||!a[x]))return;}
 ++pins;
 assert(quota==10&&paired==1);
 vector<int>X;
 for(U b=pos|neg;b;b&=b-1)if(a[tz(b)])X.push_back(tz(b));
 assert(X.size()==9);
 int up=0;for(int x=0;x<128;x++)if(!q[x]&&!a[x])++up;
 for(int x:X)if(!q[x])--up;
 ++hist[up+64];
 for(int p:{1,2})if(up>=18+4*p){
   ++budgets[p];
   means[p]+=meanScreen(sigma,q,X,up,p);
 }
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
 assert((quota==10||quota==12||quota==14)&&paired>=0&&paired<=14-quota);
 for(int x=0;x<128;x++){
  int t=7-2*popcount(unsigned(x&63))+(atoi(argv[3])?atoi(argv[5])*chi(x,(1<<atoi(argv[3]))-1):0);a[x]=(t+130)%3-1;
  if(x<64)(a[x]?Uloc:Zloc).push_back(x);
 }
 assert(2*int(Uloc.size())==atoi(argv[4]));A=a;H(A);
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
 for(int p:{1,2})printf("totalPairs=%d budget=%lld means=%lld\n",p,budgets[p],means[p]);
 for(int u=-64;u<=64;u++)if(hist[u+64])printf("upper=%d count=%lld\n",u,hist[u+64]);
}
