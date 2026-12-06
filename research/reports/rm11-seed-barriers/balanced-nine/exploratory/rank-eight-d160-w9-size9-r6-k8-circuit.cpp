#include <cstdlib>
#include <cstdint>
#include <array>
#include <bit>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cassert>
#include <climits>
#include <unordered_set>
#include <numeric>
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
int quota,paired,center,totalPCap,TOTAL,SIZ;
Row projectedNeg;
array<int,64> phaseHull;
array<array<U,2>,64> affineHull;
array<unsigned,2> phaseOut;
long long hullPass;
array<unsigned,64> sep,bad;
array<long long,10> capacity{},means{};
using R=array<int,128>;
array<int,128> ok;
array<int,64> positiveCount{},negativeCount{};
vector<int> Uloc,Zloc;
array<int,7> G;
vector<R> remains;
long long projectedCount,projectNodes,liftNodes,scalar,rank6,pins;
int minv[18][128],maxv[18][128];
struct L{U pos,neg;R count;};
vector<vector<L>> opt;
bool meanScreen(const Row& sig,const Row& W,const vector<int>& X,int upper,int p){
 const int m=40-TOTAL-SIZ,k=quota,np=paired;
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
  const int oppositeOccupied=count_if(mod.begin(),mod.end(),[](auto z){return z.second==4;});
  const int wo=128+TOTAL-center-3*p,ko=TOTAL-p-quota;
  assert(wo>=0&&wo%3==(2*m)%3);
  const int energy=128*(wo+3*ko+6*oppositeOccupied);
  assert(energy>=0);
  if(energy<(36*128-32*m)||(energy-(36*128-32*m))%96)return false;
  const int hTarget=(energy-(36*128-32*m))/96;
  static constexpr int hmin[7]={6,4,2,1,0,0,0}; // means -18,-14,...,6
  static constexpr int hmax[7]={6,4,3,3,1,0,0};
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
     int lo=0,hi=0,enLo=0,enHi=0;
     for(auto c:cuts){
      const int n=pc(c.neg&in);
      if(!(c.allowed>>n&1))return false;
      int mu=c.root-2*loss+4*n;
      enLo+=hmin[(mu+18)/4];enHi+=hmax[(mu+18)/4];
      if(enLo>hTarget)return false;
      switch(mu){
       case 6:case -18:break;
       case 2:case -14:++lo;++hi;break;
       case -2:case -10:++lo;hi+=2;break;
       case -6:hi+=2;break;
      }
      if(lo>m)return false;
     }
     return hi>=m&&enHi>=hTarget;
    }
    U add=0,drop=(corr==freeCorr?avail&ordinarySites:0),best=avail;
    int quality=1000, occLo=0,occHi=0,enLo=0,enHi=0;
    for(auto c:cuts){
     U b=c.neg&avail;int n=pc(c.neg&in),u=pc(b);
     int l=max(0,need-left+u),h=min(need,u);
     uint32_t mask=c.allowed&((1u<<(n+h+1))-1)&~((1u<<(n+l))-1);
     if(!mask)return false;
     occLo+=!(mask&c.optionalZero);
     occHi+=(mask&c.possibleTwo)?2:bool(mask&c.possibleOne);
     if(occLo>m)return false;
     const int mn=countr_zero(mask),mx=31-countl_zero(mask);
     enLo+=hmin[(c.root-2*loss+4*mx+18)/4];
     enHi+=hmax[(c.root-2*loss+4*mn+18)/4];
     if(enLo>hTarget)return false;
     l=mn-n;h=mx-n;
     if(!h)drop|=b;
     if(l==u)add|=b;
     if(l==need)drop|=avail^b;
     if(h==need-left+u)add|=avail^b;
     int score=8*(h-l)+min(u,left-u);
     if(0<u&&u<left&&score<quality){quality=score;best=2*u<=left?b:avail^b;}
    }
    if(occHi<m||enHi<hTarget||(add&drop))return false;
    if(add||drop){in|=add;avail&=~(add|drop);continue;}
    U b=best&-best;
    return self(self,in,avail^b)||self(self,in|b,avail^b);
   }
  };
  return rec(rec,0,(U(1)<<L.size())-1);
 };

 int ko=TOTAL-p-k;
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
  int remaining=upper-(2*k+2*(center-(60+3*TOTAL-SIZ))/3)-4*p-r;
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
void result(U pos,U neg,const R& now){
 ++scalar;
 Row q{};
 for(int y=0;y<64;y++){
  q[y]=phaseHull[y];
  int n=now[64+y];
  unsigned a=(phaseOut[0]>>n)&1,b=(phaseOut[1]>>n)&1;
  assert(a+b==1);
  q[64+y]=b;
 }
 if((scalar&4095)==1){
  R raw{};
  for(U u=pos;u;u&=u-1)raw[tz(u)]=1;
  for(U u=neg;u;u&=u-1)raw[tz(u)]=-1;
  H(raw);
  for(int y=0;y<128;y++){
   int z=2*A[y]-6*raw[y];
   assert((pal(z)||pal(-z))&&q[y]==!pal(z));
  }
 }
 if(rankq(q)!=6)return;
 ++rank6;
 for(int& t:q)t=1-2*t;
 const Row sig=q;
 H(q);
 for(U b=pos;b;b&=b-1){int x=tz(b);if(q[x]!=16&&(q[x]||!a[x]))return;}
 for(U b=neg;b;b&=b-1){int x=tz(b);if(q[x]!=-16&&(q[x]||!a[x]))return;}
 ++pins;
 int up=0;
 for(int x=0;x<128;x++)if(!q[x]&&!a[x])++up;
 vector<int>X;
 for(U b=pos|neg;b;b&=b-1){int x=tz(b);if(a[x]){X.push_back(x);if(!q[x])--up;}}
 for(int p=paired;p<=totalPCap;p++)if(up>=2*quota+2*(center-(60+3*TOTAL-SIZ))/3+4*p){
   ++capacity[p];
   if(meanScreen(sig,q,X,up,p)){
     ++means[p];
     printf("live p=%d up=%d +",p,up);
     for(U b=pos;b;b&=b-1)printf(" %d",tz(b));
     printf(" -");for(U b=neg;b;b&=b-1)printf(" %d",tz(b));
     puts("");fflush(stdout);
   }
 }
}

void lift(int at,U pos,U neg,R& now){
 ++liftNodes;
 U affine=~U(0);
 for(int x=0;x<64;x++){
  int y=x+64;
  int lo=now[y]+minv[at][y],d=maxv[at][y]-minv[at][y];
  unsigned m=((1u<<(d+1))-1)<<lo;
  const bool z=phaseOut[0]&m, o=phaseOut[1]&m;
  if(!z&&!o)return;
  if(z!=o){affine&=affineHull[x][int(o)^phaseHull[x]];if(!affine)return;}
 }
 if(at==int(opt.size())){result(pos,neg,now);return;}
 for(const auto& v:opt[at]){
  for(int y=64;y<128;y++)now[y]+=v.count[y];
  lift(at+1,pos|v.pos,neg|v.neg,now);
  for(int y=64;y<128;y++)now[y]-=v.count[y];
 }
}
vector<array<int,64>> orbitMap;
unordered_set<uint64_t> seenOrbit;
long long orbitCalls;
void setupOrbits(int e,int e2){
 array<int,9> q={0,1,2,4,8,16,32,e,e2}, perm{};
 iota(perm.begin(),perm.end(),0);
 do {
  int t=q[perm[0]],L[6];
  for(int i=0;i<6;i++)L[i]=q[perm[i+1]]^t;
  auto forward=[&](int y){int h=t;for(int i=0;i<6;i++)if(y>>i&1)h^=L[i];return h;};
  if(forward(e)!=q[perm[7]]||forward(e2)!=q[perm[8]])continue;
  array<int,64> m{};
  uint64_t used=0;
  for(int x=0;x<64;x++){
   for(int i=0;i<6;i++)if(chi(x,L[i])<0)m[x]|=1<<i;
   assert(a[x]==chi(x,t)*a[m[x]]);
   used|=uint64_t(1)<<m[x];
  }
  assert(used==~uint64_t(0));
  orbitMap.push_back(m);
 }while(next_permutation(perm.begin(),perm.end()));
 assert(orbitMap.size()==1296);
}
bool newOrbit(){
 int xs[8],n=0;
 uint64_t k=0;
 for(int x=0;x<64;x++)if(positiveCount[x]+negativeCount[x]){
  assert(n<8&&positiveCount[x]+negativeCount[x]==1&&a[x]);
  xs[n++]=x;k|=uint64_t(1)<<x;
 }
 assert(n==8);
 if(seenOrbit.contains(k))return false;
 for(const auto& f:orbitMap){
  uint64_t v=0;
  for(int x:xs)v|=uint64_t(1)<<f[x];
  seenOrbit.insert(v);
 }
 ++orbitCalls;
 return true;
}
void options(){
 ++projectedCount;opt.clear();G.fill(0);
 for(int x=0;x<64;x++)if(positiveCount[x]+negativeCount[x]){
  int v=x|64;bool independent=false;
  for(int b=6;b>=0;b--)if(v>>b&1){
   if(G[b])v^=G[b];else{G[b]=v;independent=true;break;}
  }
  opt.push_back({});
  for(unsigned p=0;p<2;p++)if(popcount(p)==positiveCount[x])for(unsigned n=0;n<2;n++)if(!(p&n)&&popcount(n)==negativeCount[x]&&(!independent||((p|n)&1))){
   L e{};
   for(int j=0;j<2;j++)if((p|n)>>j&1){
    int t=x+64*j,g=(p>>j&1)?1:-1;
    (g==1?e.pos:e.neg)|=U(1)<<t;
    for(int y=64;y<128;y++)e.count[y]+=int(g*chi(t,y)<0);
   }
   opt.back().push_back(e);
  }
 }
 sort(opt.begin(),opt.end(),[](const auto& x,const auto& y){return x.size()<y.size();});
 int size=opt.size();assert(size<18);
 for(int y=64;y<128;y++)minv[size][y]=maxv[size][y]=0;
 for(int i=size-1;i>=0;i--)for(int y=64;y<128;y++){
  int lo=2,hi=0;
  for(const auto& v:opt[i]){lo=min(lo,v.count[y]);hi=max(hi,v.count[y]);}
  minv[i][y]=minv[i+1][y]+lo;maxv[i][y]=maxv[i+1][y]+hi;
 }
 R zero{};lift(0,0,0,zero);
}


bool hullPhase(){
 if(quota==8&&center==72){
  int twice=0,rr=0,origin=-1,B[6]={};
  for(int x=0;x<64;x++){
   int n=positiveCount[x]+negativeCount[x];if(!n)continue;
   twice+=n==2;if(twice>1)return false;
   if(origin<0)origin=x;
   int z=x^origin;
   for(int b=5;b>=0;b--)if(z>>b&1){
    if(B[b])z^=B[b];else{B[b]=z;++rr;break;}
   }
  }
  if(rr<5)return false;
 }
 int gram[6]={},xr=0;
 for(int x=0;x<64;x++)if((positiveCount[x]+negativeCount[x])&1){
  xr^=x;
  for(int i=0;i<6;i++)if(x>>i&1)gram[i]^=x;
 }
 assert(!xr);
 int B[6]={},rank=0;
 for(int i=0;i<6;i++){
  assert(!(gram[i]>>i&1));
  int v=gram[i];
  for(int b=5;b>=0;b--)if(v>>b&1){if(B[b])v^=B[b];else {B[b]=v;++rank;break;}}
 }
 if(rank<4)return false;
 int linear=0;
 for(int i=0;i<6;i++)linear|=(phaseHull[1<<i]^phaseHull[0])<<i;
 for(int y=0;y<64;y++){
  int u=phaseHull[0]^(popcount(unsigned(linear&y))&1);
  for(int i=0;i<6;i++)if(y>>i&1)u^=popcount(unsigned(gram[i]&y&((1<<i)-1)))&1;
  if(u!=phaseHull[y])return false;
 }
 ++hullPass;return true;
}
array<U,64> negMask;
U urange, lowSlot, seededIn, seededFixed;
void project(U in,U avail,int required,const array<unsigned,64>& allow){
 ++projectNodes;
 for(;;){
  int need=required-pc(in),left=pc(avail);
  if(need<0||need>left)return;
  if(!need||need==left){
   if(need)in|=avail;
   for(int y=0;y<64;y++)if(!(allow[y]>>pc(negMask[y]&in)&1))return;
   for(size_t i=0;i<Uloc.size();i++){
    int n=unsigned(in>>(2*i))&3;
    assert(n!=2);
    (a[Uloc[i]]>0?positiveCount:negativeCount)[Uloc[i]]=popcount(unsigned(n));
   }
   for(int y=0;y<64;y++){
    const int n=projectedNeg[y]+pc(negMask[y]&in),v=2*A[y]-6*(quota-2*n);
    assert(pal(v)||pal(-v));phaseHull[y]=!pal(v);
   }
   if(hullPhase()&&newOrbit())options();
   return;
  }
  U add=0,drop=0,best=avail;int quality=1000;
  for(int y=0;y<64;y++){
   U d=negMask[y]&avail;
   int n=pc(negMask[y]&in),u=pc(d);
   int lo=max(0,need-left+u),hi=min(need,u);
   unsigned m=allow[y]&((1u<<(n+hi+1))-1)&~((1u<<(n+lo))-1);
   if(!m)return;
   lo=countr_zero(m)-n;hi=31-countl_zero(m)-n;
   if(!hi)drop|=d;
   if(lo==u)add|=d;
   if(lo==need)drop|=avail^d;
   if(hi==need-left+u)add|=avail^d;
   int score=10*(hi-lo)+min(u,left-u);
   if(u>0&&u<left&&score<quality){quality=score;best=2*u<=left?d:avail^d;}
  }
  if(add||drop){
   add|=(add&~lowSlot)>>1;
   drop|=(drop&lowSlot)<<1;
   if((add&drop)||(drop&in)||(add&~(in|avail)))return;
   in|=add;avail&=~(add|drop);
   continue;
  }
  U bit=best&-best;
  U take=bit,leave=bit;
  if(bit&lowSlot)leave|=bit<<1;
  else take|=bit>>1;
  if(!(leave&in))project(in,avail&~leave,required,allow);
  if(!(take&~(in|avail)))project(in|take,avail&~take,required,allow);
  return;
 }
}
void choosePairs(int from,int left,R& now,unsigned active){
 const int unpaired=quota-paired;
 const int all=2*int(Uloc.size());
 for(int y=0;y<64;y++){
  int neg=remains[0][y],lo=now[y]+max(0,unpaired-all+neg),hi=now[y]+min(unpaired,neg)+left;
  if(!(unsigned(ok[y])>>lo&((1u<<(hi-lo+1))-1)))return;
 }
 if(!left){
  array<unsigned,64> allow;
  for(int y=0;y<64;y++)allow[y]=unsigned(ok[y])>>now[y];
  projectedNeg=now;project(seededIn,urange&~seededFixed,quota-paired,allow);
  return;
 }
 for(int i=from;i<int(Zloc.size());i++){
  int x=Zloc[i];if(bad[x]&active)continue;
  for(int p=0;p<=left&&p<=2;p++)for(int n=0;n<=left-p&&n<=2-p;n++)if(p+n){
   positiveCount[x]=p;negativeCount[x]=n;
   for(int y=0;y<64;y++)now[y]+=chi(x,y)<0?p:n;
   choosePairs(i+1,left-p-n,now,active&~sep[x]);
   for(int y=0;y<64;y++)now[y]-=chi(x,y)<0?p:n;
  }
  positiveCount[x]=negativeCount[x]=0;
 }
}
int main(int argc,char**argv){
 assert(argc==10&&atoi(argv[1])==8&&atoi(argv[2])==0&&atoi(argv[5])==72&&atoi(argv[8])==1&&atoi(argv[9])==0);
 TOTAL=getenv("R6_TOTAL")?atoi(getenv("R6_TOTAL")):17;
 SIZ=9;
 assert(TOTAL==9||TOTAL==11||TOTAL==13||TOTAL==15);
 quota=atoi(argv[1]);paired=atoi(argv[2]);
 assert((quota>=6&&quota<=16&&quota%2==0)&&paired>=0&&paired<=min(quota,TOTAL-quota));
 totalPCap=getenv("R6_MAXP")?atoi(getenv("R6_MAXP")):TOTAL-quota;assert(totalPCap>=paired&&totalPCap<=TOTAL-quota);
 for(int x=0;x<128;x++){
  int t=7-2*popcount(unsigned(x&63))+atoi(argv[6])*chi(x,atoi(argv[3]))+atoi(argv[7])*chi(x,atoi(argv[4]));a[x]=(t+130)%3-1;
  if(x<64)(a[x]?Uloc:Zloc).push_back(x);
 }
 center=atoi(argv[5]);assert(2*int(Uloc.size())==center);A=a;H(A);
 int h=(quota-2)/2;
 for(int y=0;y<128;y++)for(int n=(h%2)^int(y<64&&argc==8);n<=quota;n+=2){
  int z=2*A[y]-6*(quota-2*n);
  int flag=argc==10&&y<64?(atoi(argv[8])^(popcount(unsigned(y&atoi(argv[9])))&1)):0;
  if(pal((1-2*((1+h/2+n/2+flag)&1))*z))ok[y]|=1<<n;
 }

 for(int y=0;y<64;y++)ok[y]&=ok[y+64];
 for(int y=0;y<64;y++)for(int z=0;z<128;z++)
  affineHull[y][(chi(y,z&63)<0)^(z>>6)]|=U(1)<<z;
 for(int n=0;n<=quota;n++)if(ok[64]>>n&1){
  int v=-6*(quota-2*n);assert(pal(v)||pal(-v));
  phaseOut[!pal(v)]|=1u<<n;
 }
 sort(Uloc.begin(),Uloc.end(),[](int x,int z){
  auto score=[](int x){int n=0;for(int y=0;y<64;y++)if(abs(A[y])>=24&&a[x]*chi(x,y)<0)++n;return n;};
  return score(x)!=score(z)?score(x)>score(z):x<z;
 });
 remains.resize(Uloc.size()+1);
 for(int i=int(Uloc.size())-1;i>=0;i--){remains[i]=remains[i+1];for(int y=0;y<64;y++)remains[i][y ]+=2*(a[Uloc[i]]*chi(Uloc[i],y)<0);}
 for(size_t i=0;i<Uloc.size();i++){
  U b=U(1)<<(2*i);
  lowSlot|=b;urange|=b;
  for(int y=0;y<64;y++)if(a[Uloc[i]]*chi(Uloc[i],y)<0)negMask[y]|=b;
 }

 const int E=atoi(argv[3]),E2=atoi(argv[4]);
 const int F=argc==10?atoi(argv[9]):0;
 unsigned active=0;
 for(int hi=1,i=0;hi<6;hi++)for(int lo=0;lo<hi;lo++,i++){
  if((E>>hi&1)==(E>>lo&1)&&(E2>>hi&1)==(E2>>lo&1)&&(F>>hi&1)==(F>>lo&1))active|=1u<<i;
  for(int x=0;x<64;x++){
   if(((x>>hi)^(x>>lo))&1)sep[x]|=1u<<i;
   if((x>>hi&1)&&!(x>>lo&1))bad[x]|=1u<<i;
  }
 }
 const char* pfx=getenv("R6_PREFIX");
 if(pfx)for(int i=0;pfx[i];i++){
  assert(paired==0&&size_t(i)<Uloc.size()&&pfx[i]>='0'&&pfx[i]<='2');
  const U b=U(1)<<(2*i);
  seededFixed|=3*b;
  seededIn|=((U(1)<<(pfx[i]-'0'))-1)*b;
 }
 setupOrbits(E,E2);
 R zero{};choosePairs(0,paired,zero,active);
 printf("orbitCalls=%lld mapKeys=%zu\n",orbitCalls,seenOrbit.size());
 printf("k=%d paired=%d projectNodes=%lld hullPass=%lld projected=%lld liftNodes=%lld scalar=%lld rank=%lld pins=%lld\n",quota,paired,projectNodes,hullPass,projectedCount,liftNodes,scalar,rank6,pins);
 for(int p=paired;p<=totalPCap;p++)printf("p=%d capacity=%lld means=%lld\n",p,capacity[p],means[p]);
}
