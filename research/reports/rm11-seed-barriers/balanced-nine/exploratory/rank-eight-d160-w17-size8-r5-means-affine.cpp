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
int quota,paired,ww,rd,N0,liftSize,flag;
array<long long,6> budget,means;
using R=array<int,128>;
array<int,128> ok;
array<int,64> positiveCount{},negativeCount{};
array<int,7> G;
long long projectedCount,projectNodes,liftNodes,scalar,rank6,pins;
int minv[18][128],maxv[18][128];
struct L{U pos,neg;R count;int xr;};
array<int,18> xors;
Row proj;
array<array<uint64_t,2>,32> affine;
array<unsigned,2> allowedPhase;
vector<array<int,16>> periodMaps;
vector<vector<L>> opt;
bool meanScreen(const Row& sig,const Row& W,const vector<int>& X,int upper,int p){
 const int m=15,k=quota,np=paired;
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
 vector<pair<int,int>> mod;
 array<bool,128> reserved{};

 using U=__uint128_t;
 auto pc=[](U x){return popcount(uint64_t(x))+popcount(uint64_t(x>>64));};
 struct Cut{U neg;uint32_t allowed,optionalZero,possibleOne,possibleTwo;int root;};
 auto ordinary=[&](int loss,int freeCorr){
  assert(loss>=0&&loss<31);
  vector<int>L=P;
  for(int x:Z)if(!reserved[x])L.push_back(x);
  assert(L.size()<=64);
  const U ordinarySites=(U(1)<<P.size())-1;
  vector<Cut> cuts;
  for(int y:ys){
   int z=root[y];
   for(auto [x,amount]:mod)z-=amount*(W[x^j]/16)*chi(x,y);
   z*=outphase[y];
   uint32_t allowed=0,zero=0,one=0,two=0;
   for(int n=0;n<=loss;n++){
    int mu=z-2*loss+4*n;
    if(mu>=-18&&mu<=6&&(6-mu)%4==0){
      auto bit=1u<<n;
      allowed|=bit;
      if(mu==6||mu==-18||mu==-6)zero|=bit;
      if(mu!=6&&mu!=-18)one|=bit;
      if(mu==-2||mu==-6||mu==-10)two|=bit;
    }
   }
   if(!allowed)return false;
   U neg=0;
   for(size_t i=0;i<L.size();i++)if(W[L[i]^j]*outphase[y]*chi(L[i],y)<0)neg|=U(1)<<i;
   cuts.push_back({neg,allowed,zero,one,two,z});
  }
  auto rec=[&](auto&& self,U in,U avail)->bool{
   for(;;){
    int need=loss-pc(in),left=pc(avail),corr=pc(in&ordinarySites);
    if(need<0||need>left||corr>freeCorr)return false;
    if(!need||need==left){
     if(need)in|=avail;
     if(pc(in&ordinarySites)>freeCorr)return false;
     int lo=0,hi=0;
     for(auto c:cuts){
      const int n=pc(c.neg&in);
      if(!(c.allowed>>n&1))return false;
      switch(c.root-2*loss+4*n){
       case 6:case -18:break;
       case 2:case -14:++lo;++hi;break;
       case -2:case -10:++lo;hi+=2;break;
       case -6:hi+=2;break;
      }
      if(lo>m)return false;
     }
     return hi>=m;
    }
    U add=0,drop=(corr==freeCorr?avail&ordinarySites:0),best=avail;
    int quality=1000, occLo=0,occHi=0;
    for(auto c:cuts){
     U b=c.neg&avail;int n=pc(c.neg&in),u=pc(b);
     int l=max(0,need-left+u),h=min(need,u);
     uint32_t mask=c.allowed&((1u<<(n+h+1))-1)&~((1u<<(n+l))-1);
     if(!mask)return false;
     occLo+=!(mask&c.optionalZero);
     occHi+=(mask&c.possibleTwo)?2:bool(mask&c.possibleOne);
     if(occLo>m)return false;
     l=countr_zero(mask)-n;h=31-countl_zero(mask)-n;
     if(!h)drop|=b;
     if(l==u)add|=b;
     if(l==need)drop|=avail^b;
     if(h==need-left+u)add|=avail^b;
     int score=8*(h-l)+min(u,left-u);
     if(0<u&&u<left&&score<quality){quality=score;best=2*u<=left?b:avail^b;}
    }
    if(occHi<m|| (add&drop))return false;
    if(add||drop){in|=add;avail&=~(add|drop);continue;}
    U b=best&-best;
    return self(self,in,avail^b)||self(self,in|b,avail^b);
   }
  };
  return rec(rec,0,(U(1)<<L.size())-1);
 };

 int ko=17-p-k;
 const int cutbit=bit_floor(unsigned(radical));
 const int keep=127^cutbit; // representative y has y&cutbit==0
 array<int,128> zeroIndex;
 zeroIndex.fill(-1);
 for(int i=0;i<int(Z.size());i++){
   int x=Z[i]&keep;
   assert(zeroIndex[x]<0);
   zeroIndex[x]=i;
 }
 auto special=[&](auto&& self,int at,int pairs,int blanks,int loss,int freeCorr,int xr,int parity)->bool{
  if(!pairs&&!blanks){
   return !xr&&!parity&&ordinary(loss,freeCorr);
  }
  int amount=pairs?4:1;
  const int from=(!pairs&&blanks==1)?zeroIndex[xr]:at;
  const int stop=(!pairs&&blanks==1)?from+1:int(Z.size());
  if(from<at)return false;
  for(int i=from;i<stop;i++){
   int x=Z[i];
   if(reserved[x])continue;
   reserved[x]=true;mod.push_back({x,amount});
   bool last=pairs==1;
   bool ok=self(self,last?0:i+1,pairs-int(amount==4),blanks-int(amount==1),loss,freeCorr,
      pairs?xr:xr^(x&keep),pairs?parity:parity^int(W[x^j]<0));
   mod.pop_back();reserved[x]=false;
   if(ok)return true;
  }
  return false;
 };
 for(int jc=0;jc<=min(ko,p-np);jc++)for(int r=0;r<=p-np-jc;r++){
  int remaining=upper-(2*k+2*(ww-103)/3)-4*p-r;
  if(remaining<0||(remaining&1))continue;
  int loss=remaining/2;
  auto parity=[&](int y){return (r-root[y]+2+2*loss+512)%4;};
  if(parity(0)&1)continue;
  const int b0=parity(0)/2;
  int xr=0;
  bool fits=true;
  for(int b=1;b<128;b*=2)if(b&keep){
   const int v=parity(b);
   if(v&1){fits=false;break;}
   if((v/2)^b0)xr|=b;
  }
  if(!fits)continue;
  for(int y:ys)if(parity(y)!=2*(b0^(chi(xr,y)<0))){fits=false;break;}
  if(fits&&special(special,0,jc,r,loss,ko-jc,xr,b0))return true;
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
  int n=(quota-trow[y])/2,h=(quota-2)/2;
  assert(n%2==h%2&&q[y]==((1+h/2+n/2+int(y<N0)*flag)&1));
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
   if(up>=2*quota+2*(ww-103)/3+4*p){
     ++budget[p];if(!meanScreen(sigma,q,C,up,p))continue;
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
  uint64_t live=~uint64_t(0);
  for(int x=0;x<N0;x++){
   const int y=offset+x;
   int lo=now[y]+minv[at][y],d=maxv[at][y]-minv[at][y];
   unsigned mask=((1u<<(d+1))-1)<<lo;
   bool zero=mask&allowedPhase[0],one=mask&allowedPhase[1];
   if(!zero&&!one)return;
   if(zero!=one){
    live&=affine[x][int(one)^proj[x]];
    if(!live)return;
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

 auto& c=opt.back();
 c.erase(remove_if(c.begin(),c.end(),[](const L& v){
   int p=0,n=0;
   for(int i=0;i<4;i++){
    U mask=U(0xffffffff)<<(32*i);
    p|=int(bool(v.pos&mask))<<i;
    n|=int(bool(v.neg&mask))<<i;
   }
   for(const auto& m:periodMaps)if(m[p]*16+m[n]<p*16+n)return true;
   return false;
 }),c.end());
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
 assert(argc==9);
 quota=atoi(argv[1]);ww=atoi(argv[2]);flag=atoi(argv[3]);int expected=atoi(argv[4]);
 assert(quota>=12&&quota<=16&&quota%2==0&&(flag==0||flag==1));
 rd=5;N0=32;liftSize=4;
 for(int x=0;x<128;x++){
  int t=6-2*popcount(unsigned(x&31))+atoi(argv[7])*chi(x,atoi(argv[5]))+atoi(argv[8])*chi(x,atoi(argv[6]));
  a[x]=(-t+130)%3-1;
 }
 assert(count_if(a.begin(),a.end(),[](int t){return t!=0;})==ww);
 A=a;H(A);
 for(int x=0;x<32;x++)for(int z=0;z<64;z++)
   affine[x][(chi(x,z&31)<0)^(z>>5)]|=1ull<<z;
 for(int n=0;n<=quota;n++){
   const int v=-6*(quota-2*n);
   if(pal(v)||pal(-v))allowedPhase[!pal(v)]|=1u<<n;
 }
 for(int b=1;b<4;b++)for(int c=1;c<4;c++)if(c!=b){
  array<int,4> m{0,b,c,b^c};
  array<int,16> map{};
  for(int o=0;o<16;o++)for(int i=0;i<4;i++)if(o>>i&1)map[o]|=1<<m[i];
  periodMaps.push_back(map);
 }
 assert(periodMaps.size()==6);
 for(int y=N0;y<128;y++){
  assert(!A[y]);
  for(int n=0;n<=quota;n++)if(abs(quota-2*n)==2||abs(quota-2*n)==6)ok[y]|=1<<n;
 }
 while(true){
  int first;if(scanf("%d",&first)!=1)break;
   paired=0;
   for(int x=0;x<32;x++){
    int u,p,n;
    if(!x)u=first;else assert(scanf("%d",&u)==1);
    assert(scanf("%d%d",&p,&n)==2);
    assert(u>=0&&u<=4&&p>=0&&n>=0&&p+n<=4&&(a[x]?!(p+n):!u));
    positiveCount[x]=p+(a[x]>0?u:0);negativeCount[x]=n+(a[x]<0?u:0);paired+=p+n;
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
  printf("checked=%lld scalar=%lld pins=%lld\n",projectedCount,scalar,pins);fflush(stdout);
 }
 assert(projectedCount==expected);
 printf("k=%d w=%d flag=%d rows=%lld nodes=%lld scalar=%lld rank6=%lld pins=%lld\n",
     quota,ww,flag,projectedCount,liftNodes,scalar,rank6,pins);
 for(int p=0;p<=17-quota;p++)printf("p=%d budget=%lld means=%lld\n",p,budget[p],means[p]);
}
