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
void search(U in,U avail){
 ++nodes;
 for(;;){
  int need=quota-pc(in),left=pc(avail);
  if(need<0||need>left)return;
  if(!need||need==left){
   if(need)in|=avail;
   for(const auto& c:cut)if(!(c.mask>>pc(c.p&in)&1))return;
   result(in);return;
  }
  U forceIn=0,forceOut=0, best=avail;
  int quality=INT_MAX;
  for(const auto& c:cut){
   U ux=c.p&avail;
   int u=pc(ux),s=pc(c.p&in);
   int l=max(0,need-(left-u)),h=min(need,u);
   unsigned bit=c.mask&((1u<<(s+h+1))-1)&~((1u<<(s+l))-1);
   if(!bit)return;
   if(!u)continue;
   l=countr_zero(bit)-s;h=31-countl_zero(bit)-s;
   if(!h)forceOut|=ux;
   if(l==u)forceIn|=ux;
   if(l==need)forceOut|=avail^ux;
   if(h==need-(left-u))forceIn|=avail^ux;
   int score=8*(h-l)+min(u,left-u);
   if(score<quality&&u<left){quality=score;best=(2*u<=left?ux:avail^ux);}
  }
  if(forceIn&forceOut)return;
  if(forceIn||forceOut){in|=forceIn;avail&=~(forceIn|forceOut);continue;}
  U b=best&-best;
  search(in,avail^b);search(in|b,avail^b);
  return;
 }
}
int main(int argc,char**argv){
 assert(argc==4);E=atoi(argv[1]);w=atoi(argv[2]);m=atoi(argv[3]);
 assert(E>=2&&E<=7&&w>=0&&w<=7&&m>=8&&m<=32);
 while(scanf("%d",&x[0])==1){
  for(int i=1;i<E;i++)if(scanf("%d",&x[i])!=1)return 1;
  for(int i=0;i<E;i++)if(scanf("%d",&s[i])!=1)return 1;
  if(scanf("%d",&quota)!=1)return 1;
  if(quota>w)continue;
  Row v{};v[0]=1;for(int i=0;i<7;i++)v[1<<i]=1;for(int i=0;i<E;i++)v[x[i]]=s[i];
  H(v);
  for(int i=0;i<128;i++)a[i]=(-v[i]+130)%3-1;
  A=a;H(A);
  weight=0;N.clear();cut.clear();
  for(int x=0;x<128;x++)if(a[x]){++weight;N.push_back(x);}
  nodes=scalar=rank6=pin=budget=means=0;hist.fill(0);
  for(int y=0;y<128;y++){
   U mask=0;for(unsigned i=0;i<N.size();i++)if(a[N[i]]*chi(N[i],y)<0)mask|=U(1)<<i;
   int ok=0;
   for(int n=0;n<=quota;n++){
    int T=quota-2*n, z=2*A[y]-6*T;
    if(pal(z)||pal(-z))ok|=1<<n;
   }
   if(mask||!(ok&1))cut.push_back({mask,ok});
  }
  search(0,(U(1)<<N.size())-1);
  for(int i=0;i<E;i++)printf("%d ",x[i]);
  for(int i=0;i<E;i++)printf("%d ",s[i]);
  printf("k=%d w=%d nodes=%lld scalar=%lld rank=%lld pins=%lld budget=%lld means=%lld\n",quota,weight,nodes,scalar,rank6,pin,budget,means);
  fflush(stdout);
 }
}
