#include <cstdlib>
#include <cstdint>
#include <array>
#include <bit>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cassert>
#include <climits>
#include <set>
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
const Row* current;
using Q=uint64_t;
long long geom;
array<Q,64> neg{};
array<array<int,128>,128> quotient;
using S=array<unsigned char,65>;
S signature(Q a){
 S s{};int q=popcount(a);
 for(int y=1;y<64;y++)++s[abs(q-2*popcount(a&neg[y]))];
 return s;
}
array<set<S>,129> keys;
bool fits(Q occupied,int w){
 int need=w/2-popcount(occupied);
 if(need<0)return false;
 if(need>3)return true; // conservative cap: a surviving relaxation
 Q avail=~occupied;
 auto rec=[&](auto&& self,Q set,Q left,int n)->bool{
  if(!n)return keys[w].count(signature(set));
  for(;left;left&=left-1)if(self(self,set|(left&-left),left&(left-1),n-1))return true;
  return false;
 };
 return rec(rec,occupied,avail,need);
}
int geometry(const vector<int>& mark,int w,int p){
 
 for(int d=1;d<128;d++){
  Q main=0,twice=0;
  for(int x:mark){
   Q bit=Q(1)<<quotient[d][x];
   twice|=main&bit;main|=bit;
  }
  if(popcount(main)>w/2+p)continue;
  if(fits(main,w))return 1;
  if(p)for(Q b=main&~twice;b;b&=b-1){
    Q t=main^(b&-b);
    if(fits(t,w))return 1;
    if(p==2)for(Q c=b&(b-1);c;c&=c-1)if(fits(t^(c&-c),w))return 1;
  }
  if(p==2)for(Q b=twice;b;b&=b-1)if(fits(main^(b&-b),w))return 1;
 }
 return 0;
}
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
 int p=3-quota,small=145-3*p-weight;
 assert(!keys[small].empty());
 vector<int>M=Z;for(int x:X)M.push_back(x);
 geom+=geometry(M,small,p);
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
int caps[5][129];
int main(int argc,char**argv){
 for(int y=0;y<64;y++)for(int x=0;x<64;x++)if(chi(x,y)<0)neg[y]|=Q(1)<<x;
 for(int d=1;d<128;d++){
  int t=bit_floor(unsigned(d));
  for(int x=0;x<128;x++){
   int y=(x&t)?x^d:x;
   quotient[d][x]=(y&(t-1))|((y&(127^(2*t-1)))>>1);
  }
 }
 for(auto a: {array<int,3>{6,1,58}, {4,-1,76},{5,-1,76},{2,1,82},{3,1,82}}){
  Q z=0;
  for(int x=0;x<64;x++)if((7-2*popcount(unsigned(x))+a[1]*chi(x,(1<<a[0])-1)+130)%3!=1)z|=Q(1)<<x;
  assert(2*popcount(z)==a[2]);keys[a[2]].insert(signature(z));
 }
 assert(argc==3);E=atoi(argv[1]);assert(E==7);
 for(auto& row:caps)for(int& x:row)x=-1;
 FILE *f=fopen(argv[2],"r");assert(f);
 int k,w,p;
 while(fscanf(f,"%d%d%d",&k,&w,&p)==3){
   assert(0<=k&&k<5&&0<=w&&w<=128&&0<=p&&p<=9&&caps[k][w]<0);
   caps[k][w]=p;
 }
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
  nodes=scalar=rank6=pin=geom=0;
  assert(quota>=0&&quota<5&&caps[quota][weight]>=0);
  maxp=min(quota,caps[quota][weight]);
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
  }else if(quota==2){
   int delta=0;for(int q:N)delta^=q;
   for(int x=0;x<128;x++){
    int y=x^delta;if(y<=x||int(!a[x])+int(!a[y])>maxp)continue;
    U in=0;
    for(int q:{x,y})if(a[q])in|=U(1)<<(find(N.begin(),N.end(),q)-N.begin());
    for(int sx:{-1,1})if(!a[x]||a[x]==sx)for(int sy:{-1,1})if(!a[y]||a[y]==sy){
     bool ok=true;
     for(int t=0;t<128&&ok;t++){
      int v=2*A[t]-6*(sx*chi(x,t)+sy*chi(y,t));
      ok=pal(v)||pal(-v);
     }
     if(!ok)continue;
     PX.clear();FS.clear();
     if(!a[x]){PX.push_back(x);FS.push_back(sx);}
     if(!a[y]){PX.push_back(y);FS.push_back(sy);}
     result(in);
     PX.clear();FS.clear();
    }
   }
  }else if(quota==3&&maxp==0){
   int delta=0;array<int,128> at;at.fill(-1);
   for(size_t i=0;i<N.size();i++){delta^=N[i];at[N[i]]=i;}
   for(size_t i=0;i<N.size();i++)for(size_t j=i+1;j<N.size();j++){
    int x=N[i],y=N[j],z=x^y^delta;
    if(z<=y||!a[z])continue;
    bool ok=true;
    for(int t=0;t<128&&ok;t++){
     int v=2*A[t]-6*(a[x]*chi(x,t)+a[y]*chi(y,t)+a[z]*chi(z,t));
     ok=pal(v)||pal(-v);
    }
    if(ok)result((U(1)<<i)|(U(1)<<j)|(U(1)<<at[z]));
   }
  }else for(int p=0;p<=maxp;p++)pairRec(0,p);
  for(int i=0;i<E;i++)printf("%d ",x[i]);
  for(int i=0;i<E;i++)printf("%d ",s[i]);
  printf("k=%d w=%d nodes=%lld scalar=%lld rank=%lld pins=%lld geom=%lld\n",quota,weight,nodes,scalar,rank6,pin,geom);
  fflush(stdout);
 }
}
