#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <vector>
#include <functional>
#include <set>
namespace Geometry {
using namespace std;
using U=__uint128_t;
using Row=array<int,128>;
int chi(int x,int y){return 1-2*(popcount(unsigned(x&y))&1);}
int pc(U x){return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
int tz(U x){assert(x);return uint64_t(x)?countr_zero(uint64_t(x)):64+countr_zero(uint64_t(x>>64));}
void H(Row& a){for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){int b=a[x],c=a[x|d];a[x]=b+c;a[x|d]=b-c;}}
struct Split{vector<U> bins;vector<int> per;};
array<vector<Split>,7> P;
vector<int> piv;
void gen(int r,int from,U space){
 if(int(piv.size())==r){
  Split t;t.bins.resize(1<<r);
  for(int x=0;x<128;x++){
   int y=0;for(int i=0;i<r;i++)if(chi(x,piv[i])<0)y|=1<<i;
   t.bins[y]|=U(1)<<x;
   if(!y&&x)t.per.push_back(x);
  }
  P[r].push_back(move(t));return;
 }
 for(int x=from;x<128;x++){
  if(space>>x&1)continue;
  int ix=31-countl_zero(unsigned(x));
  if(!piv.empty()&&ix<=31-countl_zero(unsigned(piv.back())))continue;
  bool ok=true;
  for(int y:piv)if(x>>(31-countl_zero(unsigned(y)))&1)ok=false;
  if(!ok)continue;
  U t=space;
  for(int y=0;y<128;y++)if(space>>y&1)t|=U(1)<<(x^y);
  piv.push_back(x);gen(r,x+1,t);piv.pop_back();
 }
}
struct Target{int r,u,p;};
vector<Target> W[8][129];
using Q=uint64_t;
using Key=array<unsigned char,65>;
array<array<Q,64>,7> signs;
array<array<set<Key>,129>,7> keys;
Key signature(int r,Q Z){
 Key h{};
 int n=1<<r,q=popcount(Z);
 for(int y=1;y<n;y++)++h[abs(q-2*popcount(Z&signs[r][y]))];
 return h;
}
bool costPattern(int r,int w,const Split& t,U Z,int need,int budget){
 vector<pair<int,int>> a;
 for(int i=0;i<size_t(1<<r);i++)a.emplace_back(pc(t.bins[i]&Z),i);
 sort(a.begin(),a.end());
 int n=a.size(),nodes=0;
 array<int,65> pref{};
 for(int i=0;i<n;i++)pref[i+1]=pref[i]+a[i].first;
 auto dfs=[&](auto&& self,int i,int left,int cost,Q mask)->bool{
  if(i+left>n||cost<0||pref[i+left]-pref[i]>cost)return false;
  if(!left)return keys[r][w].count(signature(r,mask));
  // A capped exploratory branch is retained, never excluded.
  if(++nodes>20000)return true;
  if(self(self,i+1,left-1,cost-a[i].first,mask|(Q(1)<<a[i].second)))return true;
  return self(self,i+1,left,cost,mask);
 };
 return dfs(dfs,0,need,budget,0);
}
bool possible(U Z,const Row& d,Target v){
 int r=v.r,sz=128>>r,q=v.u/sz;
 assert(v.u%sz==0&&q>0&&q<=(1<<r));
 int in=pc(Z)-v.p;
 if(in>v.u)return false;
 if(in<=0)return true;
 const int L=in/q,need=q*L*(L-1)/2+(in%q)*L;
 int maxd=*max_element(d.begin()+1,d.end());
 if((sz-1)*maxd<need)return false;
 for(const auto& t:P[r]){
  int sum=0;for(int x:t.per)sum+=d[x];
  if(sum<need)continue;
  array<int,65> cnt{};
  for(U b:t.bins)++cnt[pc(b&Z)];
  int to=(1<<r)-q,out=0;
  for(int c=0;to;c++){int t=min(to,cnt[c]);out+=t*c;to-=t;}
  if(out>v.p)continue;
  int h=r==6&&v.u==86?15:r==5&&v.u==84?10:r==4&&v.u==88?4:0;
  if(!h){if(costPattern(r,v.u,t,Z,(1<<r)-q,v.p))return true;else continue;}
  const int z=(1<<r)-q;assert(z==h+(r==6?6:1));
  array<int,64>a{};
  for(int i=0;i<(1<<r);i++)a[i]=pc(t.bins[i]&Z);
  for(int l=1;l<(1<<r);l++)for(int s:{0,1}){
   array<int,9>b{},c{};
   for(int i=0;i<(1<<r);i++)
    if(int(chi(i,l)<0)==s)++b[a[i]];else ++c[a[i]];
   int H=h,tot=0;
   for(int i=0;H;i++){int take=min(H,b[i]);tot+=take*i;H-=take;}
   for(int i=0,T=z-h;T;i++){int take=min(T,c[i]);tot+=take*i;T-=take;}
   if(tot<=v.p && costPattern(r,v.u,t,Z,(1<<r)-q,v.p))return true;
  }
 }
 return false;
}
bool has(U Z,int r,int w,int p) {
 Row d{};
 for(U s=Z;s;s&=s-1){int a=tz(s);for(U t=s&(s-1);t;t&=t-1)++d[a^tz(t)];}
 return possible(Z,d,{r,w,p});
}
void init(const char* path,int r,int u){
 for(int y=0;y<(1<<r);y++)for(int x=0;x<(1<<r);x++)if(chi(x,y)<0)signs[r][y]|=Q(1)<<x;
 FILE* f=fopen(path,"r");assert(f);
 int rr,ww;unsigned long long z;
 while(fscanf(f,"%d%d%llu",&rr,&ww,&z)==3)if(rr==r&&ww==u)keys[r][u].insert(signature(r,z));
 fclose(f);assert(!keys[r][u].empty());gen(r,1,1);
}
}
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
int E,w,m,quota,weight,smallR,smallW,pairedTotal;
long long live;
U centeredZeros;
array<int,7>x,s;
vector<int>N;
struct Cut{U p;int mask;};
vector<Cut> cut;
long long nodes,scalar,rank6,pin,budget,means;
array<long long,129> hist;
vector<int> Z,PX,FS;
int maxp, chosenCount;
bool detailed;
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
 U aug=centeredZeros;for(int x:X)aug|=U(1)<<x;
 if(Geometry::has(aug,smallR,smallW,pairedTotal))++live;
 if(detailed){printf("pin w=%d k=%d p=%zu",weight,quota,PX.size());for(int x:X)printf(" %d",x);for(unsigned i=0;i<PX.size();i++)printf(" p%d:%d",PX[i],FS[i]);putchar('\n');}

}
extern int position[128];
extern int xrSupport;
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
  if(need<=2){
   int xr=xrSupport;
   for(int x:PX)xr^=x;
   for(U b=in;b;b&=b-1)xr^=N[tz(b)];
   auto exact=[&](U got){
    for(const auto& c:cut)if(!(c.mask>>pc(c.p&got)&1))return;
    result(got);
   };
   if(need==1){
    int j=position[xr];if(j>=0&&(avail>>j&1))exact(in|(U(1)<<j));
   }else for(U b=avail;b;b&=b-1){
    int i=tz(b),j=position[N[i]^xr];
    if(j>i&&(avail>>j&1))exact(in|(U(1)<<i)|(U(1)<<j));
   }
   return;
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
int caps[8][129];
int position[128];
int xrSupport;
int main(int argc,char**argv){
 assert(argc==7);E=atoi(argv[1]);assert(E>=3&&E<=7);
 smallR=atoi(argv[3]);smallW=atoi(argv[4]);pairedTotal=atoi(argv[5]);Geometry::init(argv[6],smallR,smallW);
 for(auto& row:caps)fill(begin(row),end(row),-1);
 FILE* f=fopen(argv[2],"r");assert(f);
 int k,w,p;
 while(fscanf(f,"%d %d %d",&k,&w,&p)==3)caps[k][w]=p;
 fclose(f);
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
  nodes=scalar=rank6=pin=live=0;centeredZeros=0;for(int x:Z)centeredZeros|=U(1)<<x;
  maxp=caps[quota][weight];
  assert(maxp>=0&&maxp<=quota);
  fill(begin(position),end(position),-1);xrSupport=0;
  for(unsigned i=0;i<N.size();i++){position[N[i]]=i;xrSupport^=N[i];}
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
  }else for(int p=0;p<=maxp;p++)pairRec(0,p);
  for(int i=0;i<E;i++)printf("%d ",x[i]);
  for(int i=0;i<E;i++)printf("%d ",s[i]);
  printf("k=%d w=%d nodes=%lld scalar=%lld rank=%lld pins=%lld augmented=%lld\n",quota,weight,nodes,scalar,rank6,pin,live);
  fflush(stdout);
 }
}
