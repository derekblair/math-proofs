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
int E,w,m,quota,weight;
array<int,7>x,s;
vector<int>N;
struct Cut{U p;int mask;};
vector<Cut> cut;
long long nodes,scalar,rank6,pin,budget,means;
array<long long,129> hist;
// Test the radical means on one fixed complementary phase support.
// All other affine extensions with this same support translate the
// mean list, so are redundant.
bool meanScreen(const Row& sig,const Row& W,const vector<int>& X,int loss){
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
 auto leaf=[&](){
  int lo=0,hi=0;
  for(int y:ys){
   int z=root[y];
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
 int left=w-int(X.size());
 for(int nr=0;nr<=left&&nr<=loss;nr++)if(prec(prec,0,nr,loss-nr))return true;
 return false;
}
void result(U in){
 ++scalar;
 Row q{};
 vector<int>X;
 for(;in;in&=in-1)X.push_back(N[tz(in)]);
 for(int y=0;y<128;y++){
  int T=0;for(int x:X)T+=a[x]*chi(x,y);
  int z=2*A[y]-6*T;
  assert(pal(z)||pal(-z));
  q[y]=!pal(z);
 }
 if(rankq(q)!=6)return;
 ++rank6;
 for(int& t:q)t=1-2*t;
 const Row sigma=q;H(q);
 for(int x:X)if(q[x]&&q[x]!=16*a[x])return;
 ++pin;
 int up=0;
 for(int x=0;x<128;x++)if(!q[x]&&!a[x])++up;
 for(int x:X)if(!q[x])--up;
 ++hist[up+64];
 int arg=m+128+w-weight+3*(w-quota);
 if(arg%3)return;
 int need=72-2*arg/3;
 if(up<need)return;
 ++budget;
 if(!((up-need)&1)&&meanScreen(sigma,q,X,(up-need)/2))++means;

}
using R=array<int,128>;
array<int,128> ok;
vector<int> X, mult;
vector<R> remaining;
long long projectedCount,projectNodes,liftNodes;
int G[6];
int minv[22][128],maxv[22][128];
struct L{U set;R neg;};
vector<vector<L>> opt;
void lift(int at,U in,R& now){
 ++liftNodes;
 for(int y=32;y<128;y++)if(!(unsigned(ok[y])>> (now[y]+minv[at][y]) & ((1u<<(maxv[at][y]-minv[at][y]+1))-1)))return;
 if(at==int(opt.size())){result(in);return;}
 for(const auto& v:opt[at]){
  for(int y=32;y<128;y++)now[y]+=v.neg[y];
  lift(at+1,in|v.set,now);
  for(int y=32;y<128;y++)now[y]-=v.neg[y];
 }
}
void options(){
 ++projectedCount;
 opt.clear();fill(begin(G),end(G),0);
 for(unsigned i=0;i<X.size();i++)if(mult[i]){
  int v=X[i]|32;bool independent=false;
  for(int b=5;b>=0;b--)if(v>>b&1){
   if(G[b])v^=G[b];else{G[b]=v;independent=true;break;}
  }
  opt.push_back({});
  for(unsigned h=1;h<16;h++)if(popcount(h)==mult[i]&&(!independent||(h&1))){
   L p{};
   for(int j=0;j<4;j++)if(h>>j&1){
    int x=X[i]+32*j;auto it=find(N.begin(),N.end(),x);assert(it!=N.end());
    p.set|=U(1)<<(it-N.begin());
    for(int y=32;y<128;y++)p.neg[y]+=int(a[x]*chi(x,y)<0);
   }
   opt.back().push_back(p);
  }
 }
 sort(opt.begin(),opt.end(),[](const auto& x,const auto& y){return x.size()<y.size();});
 int size=opt.size();
 for(int y=32;y<128;y++)minv[size][y]=maxv[size][y]=0;
 for(int i=size-1;i>=0;i--)for(int y=32;y<128;y++){
  int lo=4,hi=0;
  for(const auto& v:opt[i]){lo=min(lo,v.neg[y]);hi=max(hi,v.neg[y]);}
  minv[i][y]=minv[i+1][y]+lo;maxv[i][y]=maxv[i+1][y]+hi;
 }
 R zero{};lift(0,0,zero);
}
void project(int at,int left,R& now){
 ++projectNodes;
 int u=4*(int(X.size())-at);
 if(left<0||left>u)return;
 for(int y=0;y<32;y++){
  int neg=remaining[at][y],lo=now[y]+max(0,left-u+neg),hi=now[y]+min(left,neg);
  if(!(unsigned(ok[y])>>lo & ((1u<<(hi-lo+1))-1)))return;
 }
 if(at==int(X.size())){options();return;}
 int x=X[at];
 for(int k=0;k<=4&&k<=left;k++){
  mult[at]=k;project(at+1,left-k,now);
  for(int y=0;y<32;y++)now[y]+=int(a[x]*chi(x,y)<0);
  }
 for(int y=0;y<32;y++)now[y]-=(min(4,left)+1)*int(a[x]*chi(x,y)<0);
}
int main(){
 w=14;quota=14;m=17;
 for(int x=0;x<128;x++){int t=6-2*popcount(unsigned(x&31));a[x]=(-t+130)%3-1;if(a[x]){N.push_back(x);if(x<32)X.push_back(x);}}
 weight=N.size();assert(weight==84);A=a;H(A);
 for(int y=0;y<128;y++)for(int n=0;n<=14;n+=2){
   int z=2*A[y]-6*(14-2*n);
   if(pal((1-2*((int(y<32)+n/2)&1))*z))ok[y]|=1<<n;
 }
 sort(X.begin(),X.end(),[](int x,int z){
  auto score=[](int x){int n=0;for(int y=0;y<32;y++)if(A[y]==36&&a[x]*chi(x,y)<0)++n;return n;};
  return score(x)!=score(z)?score(x)>score(z):x<z;
 });
 mult.resize(X.size());remaining.resize(X.size()+1);
 for(int i=int(X.size())-1;i>=0;i--){remaining[i]=remaining[i+1];for(int y=0;y<32;y++)remaining[i][y]+=4*(a[X[i]]*chi(X[i],y)<0);}
 R zero{};project(0,14,zero);
 printf("projectNodes=%lld projectedCount=%lld liftNodes=%lld scalar=%lld rank=%lld pins=%lld budget=%lld means=%lld\n",projectNodes,projectedCount,liftNodes,scalar,rank6,pin,budget,means);
}
