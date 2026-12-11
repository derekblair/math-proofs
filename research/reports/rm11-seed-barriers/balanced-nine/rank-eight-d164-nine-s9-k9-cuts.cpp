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
int e,peak,pos,quota,weight;
vector<int>N;
struct Cut{U p;int mask;};
vector<Cut> cut;
long long nodes,scalar,rank6,pin,budget,means;
array<long long,129> hist;
void result(U in){
 ++scalar;
 Row q{};
 vector<int>X;
 if(pos>=0)X.push_back(pos);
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
 int need=72-2*(16+(137-weight))/3;
 if(up<need)return;
 ++budget;
 if(up>need)return;
 for(int j=0;j<128;j++)if(!q[j]!=!q[0]){
  Row first{};
  for(int x=0;x<128;x++)if(!q[x]&&!a[x])first[x]=q[x^j]/16;
  for(int x:X)if(!q[x])first[x]=-q[x^j]/16;
  H(first);
  bool ok=true;
  for(int y=0;y<128;y++){int t=first[y]*sigma[y]*chi(j,y);if(t>6||t< -18||(6-t)%4){ok=false;break;}}
  means+=ok;
 }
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
int main(){
 for(e=2;e<=5;e++){
  Row v{};v[0]=1;for(int i=0;i<7;i++)v[1<<i]=1;v[(1<<e)-1]=1;
  H(v);
  for(int i=0;i<128;i++)a[i]=(-v[i]+130)%3-1;
  A=a;H(A);
  peak=min_element(A.begin(),A.end())-A.begin();
  quota=(A[peak]==-45?9:8);assert(A[peak]==-45||A[peak]==-39);
  weight=0;N.clear();vector<int>P;
  for(int x=0;x<128;x++)if(a[x]){
   ++weight;
   if(a[x]*chi(x,peak)==-1)N.push_back(x);else P.push_back(x);
  }
  if(quota==9)P={-1};
  nodes=scalar=rank6=pin=budget=means=0;hist.fill(0);
  for(int pp:P){
   pos=pp;cut.clear();
   for(int y=0;y<128;y++){
    U mask=0;for(unsigned i=0;i<N.size();i++)if(chi(N[i],y)<0)mask|=U(1)<<i;
    int ok=0;
    for(int n=0;n<=quota;n++){
     int T=-quota+2*n+(pos>=0?chi(pos,y):0), z=2*A[y^peak]-6*T;
     if(pal(z)||pal(-z))ok|=1<<n;
    }
    if(mask||!(ok&1))cut.push_back({mask,ok});
   }
   search(0,(U(1)<<N.size())-1);
  }
  printf("extra=%d nodes=%lld scalar=%lld rank=%lld pin=%lld budget=%lld means=%lld\n",e,nodes,scalar,rank6,pin,budget,means);
  for(int i=0;i<129;i++)if(hist[i])printf("upper=%d count=%lld\n",i-64,hist[i]);
  fflush(stdout);
 }
}
