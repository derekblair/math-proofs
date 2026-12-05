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
struct MeanCut{U negative;unsigned allowed;int y;};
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
 const int threshold=72-2*(17+128+17-ww+3*(17-quota))/3+4*p;
 auto ordinary=[&](int special,int amount,int loss,int freeCorr)->bool{
   if(loss<0)return false;
   Row root=base;
   if(special>=0)root[special]-=amount*(W[special^shift]/16);
   H(root);
   vector<int>L=P;
   for(int x:Z)if(x!=special)L.push_back(x);
   assert(L.size()<=64);
   U ordinaryCorr=(U(1)<<P.size())-1, all=(U(1)<<L.size())-1;
   vector<MeanCut> cuts;
   for(int y:Y){
      int val=root[y]*phase[y];
      unsigned ok=0;
      for(int n=0;n<=loss;n++){
        int mu=val-2*loss+4*n;
        if(mu>=-18&&mu<=6&&(6-mu)%4==0)ok|=1u<<n;
      }
      if(!ok)return false;
      U cut=0;
      for(unsigned i=0;i<L.size();i++)if((W[L[i]^shift]/16)*phase[y]*chi(L[i],y)<0)cut|=U(1)<<i;
      cuts.push_back({cut,ok,y});
   }
   auto rec=[&](auto&& self,U in,U avail)->bool{
     for(;;){
       int need=loss-pc(in),left=pc(avail),c=pc(in&ordinaryCorr);
       if(need<0||need>left||c>freeCorr)return false;
       if(!need||need==left){
         if(need)in|=avail;
         if(pc(in&ordinaryCorr)>freeCorr)return false;
         int lo=0,hi=0;
         for(const auto& z:cuts){
           int n=pc(in&z.negative);
           if(!(z.allowed>>n&1))return false;
           int mu=root[z.y]*phase[z.y]-2*loss+4*n;
           switch(mu){
             case 6:case -18:break;
             case 2:case -14:++lo;++hi;break;
             case -2:case -10:++lo;hi+=2;break;
             case -6:hi+=2;break;
           }
           if(lo>17)return false;
         }
         return hi>=17;
       }
       U add=0,drop=(c==freeCorr?avail&ordinaryCorr:0),best=avail;
       int quality=1000;
       for(const auto& z:cuts){
         U a=z.negative&avail;
         int n=pc(in&z.negative),u=pc(a);
         int l=max(0,need-left+u),h=min(need,u);
         unsigned opt=z.allowed&((1u<<(n+h+1))-1)&~((1u<<(n+l))-1);
         if(!opt)return false;
         l=countr_zero(opt)-n;h=31-countl_zero(opt)-n;
         if(!h)drop|=a;
         if(l==u)add|=a;
         if(l==need)drop|=avail^a;
         if(h==need-left+u)add|=avail^a;
         int score=8*(h-l)+min(u,left-u);
         if(0<u&&u<left&&score<quality){quality=score;best=2*u<=left?a:avail^a;}
       }
       if(add&drop)return false;
       if(add||drop){in|=add;avail&=~(add|drop);continue;}
       U b=best&-best;
       return self(self,in,avail^b)||self(self,in|b,avail^b);
     }
   };
   return rec(rec,0,all);
 };
 const int kOpp=17-p-quota;
 for(int j=0;j<=min(p-paired,kOpp);j++)for(int r=0;r<=p-paired-j;r++){
   int d=up-threshold-r;
   if(d<0||(d&1))continue;
   if(!j&&!r){if(ordinary(-1,0,d/2,kOpp))return true;}
   else{
    if(j+r>1)return true; // no exclusion claimed for unimplemented multi-special branch
    for(int x:Z)if(ordinary(x,j?4:1,d/2,kOpp-j))return true;
   }
 }
 return false;
}
void result(U pos,U neg){
 ++scalar; Row q{},trow{};
 for(U b=pos;b;b&=b-1)trow[tz(b)]=1;
 for(U b=neg;b;b&=b-1)trow[tz(b)]=-1;
 H(trow);
 for(int y=0;y<128;y++){
  int z=2*A[y]-6*trow[y];
  assert(pal(z)||pal(-z));q[y]=!pal(z);
  if(rd==5&&y<N0){int n=(quota-trow[y])/2,h=(quota-2)/2;assert(q[y]==((h/2+n/2)&1));}
 }
 if(rankq(q)!=6)return;
 ++rank6;
 for(int& t:q)t=1-2*t;
 const Row sigma=q;
 H(q);
 for(U b=pos;b;b&=b-1){int x=tz(b);if(q[x]!=16&&(q[x]||!a[x]))return;}
 for(U b=neg;b;b&=b-1){int x=tz(b);if(q[x]!=-16&&(q[x]||!a[x]))return;}
 ++pins;
 int up=0;for(int x=0;x<128;x++)if(!q[x]&&!a[x])++up;
 for(U b=pos|neg;b;b&=b-1)if(a[tz(b)]&&!q[tz(b)])--up;
 vector<int>C;
 for(U b=pos|neg;b;b&=b-1)if(a[tz(b)])C.push_back(tz(b));
 for(int p=paired;p<=17-quota;p++)
   if(up>=72-2*(17+128+17-ww+3*(17-quota))/3+4*p){
     ++budget[p];if(quota==16&&!oppositeMeans(sigma,q,C,p,up))continue;
     ++means[p];printf("residual p=%d up=%d positive=",p,up);
     for(U b=pos;b;b&=b-1)printf("%d,",tz(b));
     printf(" negative=");for(U b=neg;b;b&=b-1)printf("%d,",tz(b));
     puts("");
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
 assert(argc==4||argc==5);
 rd=atoi(argv[1]); quota=atoi(argv[2]); int expected=atoi(argv[3]);
 extra=argc==5?atoi(argv[4]):0;
 assert(rd==4&&quota==16&&(extra==3||extra==7));
 N0=1<<rd;liftSize=128/N0;ww=rd==5?84:72;
 if(rd==5)for(int x=0;x<128;x++)a[x]=(-(6-2*popcount(unsigned(x&31)))+130)%3-1;
 else for(int x=0;x<128;x++)a[x]=((5-2*popcount(unsigned(x&15))+chi(x,extra))+130)%3-1;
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
  if(rd==5){
   paired=0;
   for(int x=0;x<32;x++){
    int u,p,n;
    if(!x)u=first;else assert(scanf("%d",&u)==1);
    assert(scanf("%d%d",&p,&n)==2);
    assert(u>=0&&u<=4&&p>=0&&n>=0&&p+n<=4&&(a[x]?!(p+n):!u));
    positiveCount[x]=p+(a[x]>0?u:0);negativeCount[x]=n+(a[x]<0?u:0);paired+=p+n;
   }
  }else{
   paired=first;int pc,ps;assert(scanf("%d%d",&pc,&ps)==2);
   assert(paired==0||paired==1);
   positiveCount.fill(0);negativeCount.fill(0);
   if(paired){assert(pc>=0&&pc<16&&!a[pc]&&abs(ps)==1);(ps>0?positiveCount:negativeCount)[pc]=1;}
   for(int x=0;x<16;x++)if(a[x]){
    int n;assert(scanf("%d",&n)==1);assert(n>=0&&n<=8);
    (a[x]>0?positiveCount:negativeCount)[x]=n;
   }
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
  printf("processed=%lld scalar=%lld rank6=%lld pins=%lld residual=%lld\n",projectedCount,scalar,rank6,pins,means[0]+means[1]);fflush(stdout);
 }
 assert(projectedCount==expected);
 printf("r=%d k=%d extra=%d rows=%lld nodes=%lld scalar=%lld rank6=%lld pins=%lld budget=%lld,%lld,%lld,%lld residual=%lld,%lld,%lld,%lld\n",
     rd,quota,extra,projectedCount,liftNodes,scalar,rank6,pins,budget[0],budget[1],budget[2],budget[3],means[0],means[1],means[2],means[3]);
}
