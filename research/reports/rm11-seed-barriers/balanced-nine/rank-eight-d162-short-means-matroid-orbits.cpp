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
vector<Row> automorphisms;
long long representativeMeans;
int E,w,m,quota,weight;
array<int,7>x,s;
vector<int>N;
int position[128],xrSupport;
struct Cut{U p;int mask;};
vector<Cut> cut;
long long nodes,scalar,rank6,pin,budget,means;
array<long long,129> hist;
// Test the radical means on one fixed complementary phase support.
// All other affine extensions with this same support translate the
// mean list, so are redundant.
const int paired=0;
struct MeanCut{uint64_t negative;unsigned allowed,lo0,hi1,hi2;int y;};
bool oppositeMeans(const Row& sig,const Row& W,const vector<int>& C,int p,int up){
 int shift=0;while(shift<128&&bool(W[shift])==bool(W[0]))++shift;
 assert(shift<128);
 int radical=0;
 for(int r=1;r<128;r++){
   bool ok=true;
   for(int x=0;x<128;x++)if(bool(W[x])!=(bool(W[0])^(chi(x,r)<0))){ok=false;break;}
   if(ok){radical=r;break;}
 }
 assert(radical);
 Row phase{};
 vector<int>Z,P,Y;
 Row base{};
 for(int y=0;y<128;y++){
   phase[y]=sig[y]*chi(y,shift);
   if(y<(y^radical))Y.push_back(y);
   if(W[y])continue;
   int sign=W[y^shift]/16;assert(abs(sign)==1);
   if(!a[y]){Z.push_back(y);base[y]=sign;}
   else if(find(C.begin(),C.end(),y)!=C.end())base[y]=-sign;
   else P.push_back(y);
 }
 const int threshold=72-2*(m+128+w-weight+3*(w-quota))/3;
 auto ordinary=[&](int special,int amount,int loss,int freeCorr)->bool{
   if(loss<0)return false;
   Row root=base;
   if(special>=0)root[special]-=amount*(W[special^shift]/16);
   H(root);
   vector<int>L=P;
   for(int x:Z)if(x!=special)L.push_back(x);
   assert(L.size()<=64);
   uint64_t ordinaryCorr=(U(1)<<P.size())-1, all=(U(1)<<L.size())-1;
   vector<MeanCut> cuts;
   for(int y:Y){
      int val=root[y]*phase[y];
      unsigned ok=0,lo0=0,hi1=0,hi2=0;
      for(int n=0;n<=loss;n++){
        int mu=val-2*loss+4*n;
        if(mu>=-18&&mu<=6&&(6-mu)%4==0){
          ok|=1u<<n;
          if(mu==6||mu==-6||mu==-18)lo0|=1u<<n;
          if(mu==2||mu==-14)hi1|=1u<<n;
          if(mu==-2||mu==-6||mu==-10)hi2|=1u<<n;
        }
      }
      if(!ok)return false;
      uint64_t cut=0;
      for(unsigned i=0;i<L.size();i++)if((W[L[i]^shift]/16)*phase[y]*chi(L[i],y)<0)cut|=uint64_t(1)<<i;
      cuts.push_back({cut,ok,lo0,hi1,hi2,y});
   }
   auto rec=[&](auto&& self,uint64_t in,uint64_t avail)->bool{
     for(;;){
       int need=loss-pc(in),left=pc(avail),c=pc(in&ordinaryCorr);
       if(need<0||need>left||c>freeCorr)return false;
       if(!need||need==left){
         if(need)in|=avail;
         if(pc(in&ordinaryCorr)>freeCorr)return false;
         int lo=0,hi=0;bool oddChoice=false;
         for(const auto& z:cuts){
           int n=pc(in&z.negative);
           if(!(z.allowed>>n&1))return false;
           int mu=root[z.y]*phase[z.y]-2*loss+4*n;
           switch(mu){
             case 6:case -18:break;
             case 2:case -14:++lo;++hi;break;
             case -2:case -10:++lo;hi+=2;oddChoice=true;break;
             case -6:hi+=2;break;
           }
           if(lo>m)return false;
         }
         return hi>=m&&(oddChoice||!((m-lo)&1));
       }
       uint64_t add=0,drop=(c==freeCorr?avail&ordinaryCorr:0),best=avail;
       int quality=1000, minCount=0,maxCount=0;
       for(const auto& z:cuts){
         uint64_t a=z.negative&avail;
         int n=popcount(in&z.negative),u=popcount(a);
         int l=max(0,need-left+u),h=min(need,u);
         unsigned opt=z.allowed&((1u<<(n+h+1))-1)&~((1u<<(n+l))-1);
         if(!opt)return false;
         minCount+=!(opt&z.lo0);
         maxCount+=(opt&z.hi2)?2:bool(opt&z.hi1);
         if(minCount>m)return false;
         l=countr_zero(opt)-n;h=31-countl_zero(opt)-n;
         if(!h)drop|=a;
         if(l==u)add|=a;
         if(l==need)drop|=avail^a;
         if(h==need-left+u)add|=avail^a;
         int score=8*(h-l)+min(u,left-u);
         if(0<u&&u<left&&score<quality){quality=score;best=2*u<=left?a:avail^a;}
       }
       if(maxCount<m||add&drop)return false;
       if(add||drop){in|=add;avail&=~(add|drop);continue;}
       uint64_t b=best&-best;
       return self(self,in,avail^b)||self(self,in|b,avail^b);
     }
   };
   return rec(rec,0,all);
 };
 const int kOpp=w-p-quota;
 for(int j=0;j<=min(p-paired,kOpp);j++)for(int r=0;r<=p-paired-j;r++){
   int d=up-threshold-r;
   if(d<0||(d&1))continue;
   if(!j&&!r){if(ordinary(-1,0,d/2,kOpp))return true;}
   else{
    assert(j+r==1);
    for(int x:Z)if(ordinary(x,j?4:1,d/2,kOpp-j))return true;
   }
 }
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
 for(const auto& p:automorphisms){
  vector<int>S;for(int x:X)S.push_back(p[x]);
  sort(S.begin(),S.end());
  if(S<X)return;
 }
 ++representativeMeans;
 if(oppositeMeans(sigma,q,X,0,up))++means;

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
  if(need<=2){
   int xr=xrSupport;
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
int main(int argc,char**argv){
 assert(argc==5);E=atoi(argv[1]);w=atoi(argv[2]);m=atoi(argv[3]);
 FILE* f=fopen(argv[4],"r");assert(f);
 Row p{};
 while(fscanf(f,"%d",&p[0])==1){for(int j=1;j<128;j++)assert(fscanf(f,"%d",&p[j])==1);automorphisms.push_back(p);}
 fclose(f);
 assert(!automorphisms.empty());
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
  fill(begin(position),end(position),-1);xrSupport=0;
  for(unsigned i=0;i<N.size();i++){position[N[i]]=i;xrSupport^=N[i];}
  nodes=scalar=rank6=pin=budget=means=representativeMeans=0;hist.fill(0);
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
  printf("k=%d w=%d nodes=%lld scalar=%lld rank=%lld pins=%lld budget=%lld representativeMeans=%lld means=%lld\n",quota,weight,nodes,scalar,rank6,pin,budget,representativeMeans,means);
  fflush(stdout);
 }
}
