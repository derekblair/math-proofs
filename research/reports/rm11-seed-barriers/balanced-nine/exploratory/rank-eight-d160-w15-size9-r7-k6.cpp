#include <cstdint>
#include <cstdlib>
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
int e,peak,pos,quota,weight,k,npa,xr,cap;
U Z;
vector<int>N,positive,availablePos;
array<long long,10> pBudget;
struct Cut{U p;int mask;};
vector<Cut> cut;
long long nodes,scalar,rank6,pin,budget,means;
array<long long,129> hist;
void result(U in){
 Row q{};
 vector<int>X;
 X=positive;
 Row f{};for(int x:positive)f[x]=chi(x,peak);
 for(;in;in&=in-1){int x=N[tz(in)];X.push_back(x);f[x]=-chi(x,peak);}
 int checkXor=0;for(int x:X)checkXor^=x;
 if(checkXor!=xr)return;
 ++scalar;
 for(int y=0;y<128;y++){
  int T=0;for(int x:X)T+=f[x]*chi(x,y);
  int z=2*A[y]-6*T;
  assert(pal(z)||pal(-z));
  q[y]=!pal(z);
 }
 if(rankq(q)!=6)return;
 ++rank6;
 for(int& t:q)t=1-2*t;
 H(q);
 for(int x:X){
  if((q[x]&&q[x]!=16*f[x])||(!a[x]&&!q[x]))return;
 }
 ++pin;
 int up=0;
 for(int x=0;x<128;x++)if(!q[x]&&!a[x])++up;
 int smallpaired=0;
 for(int x:X){if(!q[x]&&a[x])--up;smallpaired+=!a[x];}
 ++hist[up+64];
 for(int p=smallpaired;p<=cap;p++)
  if(up>=2*(weight-96)/3+2*k+4*p)++pBudget[p];

}
void search(U in,U avail){
 ++nodes;
 for(;;){
  int need=quota-pc(in),left=pc(avail);
  if(need<0||need>left||pc(in&Z)>npa||pc((avail|in)&Z)<npa)return;
  if(need<0||need>left||pc(in&Z)>npa||pc((in|avail)&Z)<npa)return;
  if(!need||need==left){
   if(need)in|=avail;
   if(pc(in&Z)!=npa)return;
   for(const auto& c:cut)if(!(c.mask>>pc(c.p&in)&1))return;
   result(in);return;
  }
  U forceIn=0,forceOut=0, best=avail;
  if(pc(in&Z)==npa)forceOut|=avail&Z;
  if(pc((in|avail)&Z)==npa)forceIn|=avail&Z;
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
void configure(U avail,int posPaired){
 for(npa=0;npa<=cap-posPaired;npa++){
  cut.clear();
  for(int y=0;y<128;y++){
   U mask=0;for(unsigned i=0;i<N.size();i++)if(chi(N[i],y)<0)mask|=U(1)<<i;
   int v=0;for(int x:positive)v+=chi(x,y);
   int ok=0;
   for(int n=0;n<=quota;n++){
    int T=-quota+2*n+v,z=2*A[y^peak]-6*T;
    if(((k-T)/2%2)==((quota&1)^(chi(xr,y)<0))&&(pal(z)||pal(-z)))ok|=1<<n;
   }
   if(mask||!(ok&1))cut.push_back({mask,ok});
  }
  search(0,avail);
 }
}
void choosePos(int at,int left,U avail,int paired){
 if(!left){configure(avail,paired);return;}
 for(int i=at;i+left<=int(availablePos.size());i++){
  int x=availablePos[i];
  if(paired+int(!a[x])>cap)continue;
  auto it=find(N.begin(),N.end(),x);
  U updated=it==N.end()?avail:(avail&~(U(1)<<(it-N.begin())));
  positive.push_back(x);
  choosePos(i+1,left-1,updated,paired+int(!a[x]));
  positive.pop_back();
 }
}
int main(int argc,char**argv){
 assert(argc==5);k=atoi(argv[1]);e=atoi(argv[2]);int si=atoi(argv[3]);cap=atoi(argv[4]);assert(k==6&&e>=2&&e<=7&&(si==1||si==-1)&&cap>=0&&cap<=9);
 Row v{};v[0]=1;for(int i=0;i<7;i++)v[1<<i]=1;v[(1<<e)-1]=si;
 H(v);
 for(int i=0;i<128;i++)a[i]=(-v[i]+130)%3-1;
 A=a;H(A);
 if(*max_element(A.begin(),A.end())> -*min_element(A.begin(),A.end())){
  for(int& u:a)u=-u;
  for(int& u:A)u=-u;
 }
 peak=min_element(A.begin(),A.end())-A.begin();
 vector<int>zeros;
 for(int x=0;x<128;x++)if(a[x]){
  ++weight;xr^=x;
  if(a[x]*chi(x,peak)==-1)N.push_back(x);else availablePos.push_back(x);
 }else zeros.push_back(x);
 int n=N.size();
 N.insert(N.end(),zeros.begin(),zeros.end());availablePos.insert(availablePos.end(),zeros.begin(),zeros.end());
 assert(N.size()<128&&weight%3==0);
 Z=((U(1)<<N.size())-1)^((U(1)<<n)-1);
 for(int p=0;p<=k;p++){
  int x=2*A[peak]-6*(2*p-k);
  if(!pal(x)&&!pal(-x))continue;
  quota=k-p;
  choosePos(0,p,(U(1)<<N.size())-1,0);
 }
 printf("k=%d e=%d sign=%d weight=%d nodes=%lld scalar=%lld rank=%lld pins=%lld\n",k,e,si,weight,nodes,scalar,rank6,pin);
 for(int p=0;p<=cap;p++)printf("p=%d budget=%lld\n",p,pBudget[p]);
 for(int x=0;x<129;x++)if(hist[x])printf("upper=%d count=%lld\n",x-64,hist[x]);
}
