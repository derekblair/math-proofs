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
vector<int> Z,PX,FS;
int maxp, chosenCount;
bool detailed;
long long gHist[65]={},gFits;
const Row* current;
void result(U in){
 ++scalar;
 Row q{};
 vector<int>X;
 for(;in;in&=in-1)X.push_back(N[tz(in)]);
 for(int y=0;y<128;y++){
  int T=0;for(int x:X)T+=a[x]*chi(x,y);for(unsigned i=0;i<PX.size();i++)T+=FS[i]*chi(PX[i],y);
  int z=2*A[y]-6*T;
  assert(pal(z)||pal(-z));
  q[y]=!pal(z);
 }
 if(rankq(q)!=6)return;
 ++rank6;
 for(int& t:q)t=1-2*t;
 H(q);
 for(int x:X)if(q[x]&&q[x]!=16*a[x])return;
 for(unsigned i=0;i<PX.size();i++)if(q[PX[i]]!=16*FS[i])return;
 ++pin;
 if(quota==2&&weight==66){
  vector<int> M=Z;for(int x:X)M.push_back(x);
  int mn=64;
  for(int d=1;d<128;d++){
   U b=0;for(int x:M)b|=U(1)<<min(x,x^d);
   mn=min(mn,pc(b));
  }
  ++gHist[mn];gFits+=mn<=38;
 }
 if(detailed){printf("pin w=%d k=%d p=%zu",weight,quota,PX.size());for(int x:X)printf(" %d",x);for(unsigned i=0;i<PX.size();i++)printf(" p%d:%d",PX[i],FS[i]);putchar('\n');}

}
void search(U in,U avail){
 ++nodes;
 for(;;){
  int need=quota-int(PX.size())-pc(in),left=pc(avail);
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
void initSearch(){
 cut.clear();
 for(int y=0;y<128;y++){
  U mask=0;for(unsigned i=0;i<N.size();i++)if(a[N[i]]*chi(N[i],y)<0)mask|=U(1)<<i;
  int off=0;for(unsigned i=0;i<PX.size();i++)off+=int(FS[i]*chi(PX[i],y)<0);
  int ok=0;
  for(int n=0;n<=quota-int(PX.size());n++){
   int T=quota-2*(n+off), z=2*A[y]-6*T;
   if(pal(z)||pal(-z))ok|=1<<n;
  }
  if(mask||!(ok&1))cut.push_back({mask,ok});
 }
 U mask=0;for(unsigned i=0;i<N.size();i++)mask|=U(1)<<i;
 search(0,mask);
}
void pairRec(int at,int more){
 if(!more){initSearch();return;}
 for(int i=at;i+more<=int(Z.size());i++){
  PX.push_back(Z[i]);
  for(int f:{1,-1}){FS.push_back(f);pairRec(i+1,more-1);FS.pop_back();}
  PX.pop_back();
 }
}
int pairCap(int e,int k,int w){
 assert(e==7&&k>=0&&k<=4);
 if(k==2&&w==66)return 0;
 if(k==2&&w==30)return 0;
 if(k==3&&w==27)return 1;
 return 4-k;
}
void twice(){
 int xr=0;for(int x:N)xr^=x;
 if(!xr)return;
 for(int l=0;l<128;l++){
  int r=l^xr;if(l>=r||int(!a[l])+int(!a[r])>maxp)continue;
  for(int g:{1,-1})if(!a[l]||a[l]==g)for(int h:{1,-1})if(!a[r]||a[r]==h){
   bool p=true;
   for(int y=0;y<128;y++){int z=2*A[y]-6*(g*chi(l,y)+h*chi(r,y));if(!pal(z)&&!pal(-z)){p=false;break;}}
   if(!p)continue;
   U in=0;
   for(int x:{l,r})if(a[x])in|=U(1)<<(find(N.begin(),N.end(),x)-N.begin());
   else{PX.push_back(x);FS.push_back(x==l?g:h);}
   result(in);PX.clear();FS.clear();
  }
 }
}
int main(int argc,char**argv){
 assert(argc==2);E=atoi(argv[1]);assert(E==6||E==7);
 while(scanf("%d",&x[0])==1){
  for(int i=1;i<E;i++)if(scanf("%d",&x[i])!=1)return 1;
  for(int i=0;i<E;i++)if(scanf("%d",&s[i])!=1)return 1;
  if(scanf("%d",&quota)!=1)return 1;
  Row v{};v[0]=1;for(int i=0;i<7;i++)v[1<<i]=1;for(int i=0;i<E;i++)v[x[i]]=s[i];
  H(v);
  for(int i=0;i<128;i++)a[i]=(-v[i]+130)%3-1;
  A=a;H(A);
  weight=0;N.clear();Z.clear();
  for(int x=0;x<128;x++)if(a[x]){++weight;N.push_back(x);}else Z.push_back(x);
  nodes=scalar=rank6=pin=0;
  maxp=min(quota,pairCap(E,quota,weight));
  // For a singleton the support XOR gives its unique location.
  if(quota==1){
   int t=0;for(int x:N)t^=x;
   if(a[t]){
    U in=U(1)<<(find(N.begin(),N.end(),t)-N.begin());
    bool ok=true;for(int y=0;y<128;y++){int v=2*A[y]-6*a[t]*chi(t,y);ok&=pal(v)||pal(-v);}
    if(ok)result(in);
   }else if(maxp){
    PX={t};for(int f:{1,-1}){
     FS={f};bool ok=true;for(int y=0;y<128;y++){int v=2*A[y]-6*f*chi(t,y);ok&=pal(v)||pal(-v);}
     if(ok)result(0);
    }PX.clear();FS.clear();
   }
  }else if(quota==2)twice();
  else for(int p=0;p<=maxp;p++)pairRec(0,p);
  for(int i=0;i<E;i++)printf("%d ",x[i]);
  for(int i=0;i<E;i++)printf("%d ",s[i]);
  printf("k=%d w=%d nodes=%lld scalar=%lld rank=%lld pins=%lld\n",quota,weight,nodes,scalar,rank6,pin);
  
 }
 for(int m=0;m<=64;m++)if(gHist[m])printf("min=%d forms=%lld\n",m,gHist[m]);
 printf("geometry=%lld\n",gFits);
}
