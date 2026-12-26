#include <set>
#include <string>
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
int ex1,ex2,peak,quota,weight,k,npa,xr,cap,SIZ,TOTAL;
array<int,128> negAt;
int negTarget;
int listPos,posID,modeP,shardN=1,shardI=0,npre=0,bpre=0,needJ=-1;
set<string> seenPositive;
int fixedRad,fixedHalf,negOddTarget,oppRoom;
unsigned oddCountMask;
U oppMask,oddMask;

U Z;
vector<int>N,positive,availablePos;
array<long long,10> pBudget,pMeans;
struct Cut{U p;int mask;};
vector<Cut> cut;
long long nodes,scalar,rank6,pin,budget,means;
array<long long,129> hist;
bool meanScreen(const Row& sig,const Row& W,const vector<int>& X,int upper,int p,int np){
 const int m=40-TOTAL-SIZ;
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
  const int wo=128+TOTAL-weight-3*p,ko=TOTAL-p-k;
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
  int remaining=upper-(2*k+2*(weight-(60+3*TOTAL-SIZ))/3)-4*p-r;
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
Row basePhase;
array<int,7> baseGram;
array<array<int,2>,128> zeroHalf;
bool allPins;
long long early;
bool setupPhase(){
 for(int y=0;y<128;y++){
  int d=(quota&1)^(chi(xr,y^peak)<0);
  const int v=2*A[y]-6*(k-2*d);
  if((v&15)!=4&&(v&15)!=12)return false;
  basePhase[y]=(v&15)==4;
 }
 for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(x&d)basePhase[x]^=basePhase[x^d];
 for(unsigned x=0;x<128;x++)if(popcount(x)>2&&basePhase[x])return false;
 for(int i=0;i<7;i++){
  baseGram[i]=0;
  for(int j=0;j<7;j++)if(i!=j&&basePhase[(1<<i)^(1<<j)])baseGram[i]|=1<<j;
 }
 return true;
}
bool fastPhase(Row& q,const vector<int>& X,const Row& f,int& radical,int& half){
 auto gram=baseGram;
 array<int,7> delta{};
 int n0=0;
 for(int j=0;j<7;j++)if(xr>>j&1)gram[j]^=xr^(1<<j);
 for(int x:X){
  n0+=f[x]<0;
  for(unsigned z=x;z;z&=z-1){
   int j=countr_zero(z);
   gram[j]^=x^(1<<j);
   delta[j]+=f[x];
  }
 }
 int rank=0,R[7]={};
 for(int x:gram)for(int j=6;j>=0;j--)if(x>>j&1){
  if(R[j])x^=R[j];else{R[j]=x;++rank;break;}
 }
 if(rank!=6)return false;
 radical=0;
 for(int i=0;i<7;i++){
  if(!R[i]||(popcount(unsigned(R[i]&radical))&1))radical|=1<<i;
 }
 assert(radical);
 q[0]=basePhase[0]^((n0>>1)&1);
 int L=0;
 for(int i=0;i<7;i++)L|=(basePhase[1<<i]^((n0>>1)&1)^(((n0+delta[i])>>1)&1))<<i;
 half=popcount(unsigned(radical&L))&1;
 for(unsigned z=radical;z;z&=z-1){
  int i=countr_zero(z);half^=popcount(unsigned(gram[i]&(z&(z-1))))&1;
 }
 int nPaired=0,U=zeroHalf[radical][half^1];
 for(int x:X){
  const bool out=(chi(x,radical)<0)!=half;
  if(!a[x]){++nPaired;if(out&&!allPins){++early;return false;}}
  if(out)--U;
 }
 if(fixedRad&&(radical!=fixedRad||(half^1)!=fixedHalf)){++early;return false;}
 if(!allPins&&U<2*(weight-(60+3*TOTAL-SIZ))/3+2*k+4*nPaired){++early;return false;}
 for(unsigned y=1;y<128;y++){
  const int i=countr_zero(y),z=y&(y-1);
  q[y]=q[z]^((L>>i)&1)^(popcount(unsigned(gram[i]&z))&1);
 }
 if((scalar&4095)==1){
  for(int y=0;y<128;y++){
   int T=0;for(int x:X)T+=f[x]*chi(x,y);
   int z=2*A[y]-6*T;
   assert((pal(z)||pal(-z))&&q[y]==!pal(z));
  }
  assert(rankq(q)==6);
 }
 return true;
}
void result(U in){
 Row q{};
 vector<int>X;
 X=positive;
 Row f{};for(int x:positive)f[x]=chi(x,peak);
 for(;in;in&=in-1){int x=N[tz(in)];X.push_back(x);f[x]=-chi(x,peak);}
 int checkXor=0;for(int x:X)checkXor^=x;
 if(checkXor!=xr)return;
 ++scalar;
 int radical,half;
 if(!fastPhase(q,X,f,radical,half))return;
 ++rank6;
 for(int& t:q)t=1-2*t;
 const Row sigma=q;
 H(q);
 for(int x:X){
  if((q[x]&&q[x]!=16*f[x])||(!a[x]&&!q[x]))return;
 }
 ++pin;
 int up=0;
 for(int x=0;x<128;x++)if(!q[x]&&!a[x])++up;
 int smallpaired=0;
 for(int x:X){if(!q[x]&&a[x])--up;smallpaired+=!a[x];}
 if(allPins){
  int upper=zeroHalf[radical][half^1];
  for(int x:X)if((chi(x,radical)<0)!=half)--upper;
  assert(up==upper);
  for(int x=0;x<128;x++)assert(bool(q[x])==((chi(x,radical)<0)==half));
 }
 ++hist[up+64];
 vector<int>C;for(int x:X)if(a[x])C.push_back(x);
 for(int p=smallpaired;p<=cap;p++)if(up>=2*(weight-(60+3*TOTAL-SIZ))/3+2*k+4*p){
   ++pBudget[p];
   if(meanScreen(sigma,q,C,up,p,smallpaired)){
     ++pMeans[p];printf("live p=%d j=%d up=%d",p,smallpaired,up);
     for(int x:X)printf(" %d:%d",x,f[x]);
     puts("");fflush(stdout);
   }
 }

}
inline void acceptSet(U in){
 if(pc(in&Z)!=npa)return;
 if(fixedRad){
  if(pc(in&oppMask)>oppRoom||!(oddCountMask>>pc(in&oddMask)&1))return;
  int v=negOddTarget;
  for(U b=in&oddMask;b;b&=b-1)v^=N[tz(b)];
  if(v)return;
 }
 for(const auto& c:cut)if(!(c.mask>>pc(c.p&in)&1))return;
 result(in);
}
void search(U in,U avail){
 ++nodes;
 for(;;){
  int need=quota-pc(in),left=pc(avail);
  if(need<0||need>left||pc(in&Z)>npa||pc((avail|in)&Z)<npa)return;
  if(need<0||need>left||pc(in&Z)>npa||pc((in|avail)&Z)<npa)return;
  if(fixedRad){
   int bound=oppRoom-pc(in&oppMask);
   if(bound<0||need-pc(avail&~oppMask)>bound)return;
   if(!bound&&(avail&oppMask)){avail&=~oppMask;continue;}
  }
  if(!need||need==left){acceptSet(need?in|avail:in);return;}
  if(need<=2){
   int x=negTarget;
   for(U v=in;v;v&=v-1)x^=N[tz(v)];
   if(need==1){
    if(negAt[x]>=0){U mask=U(1)<<negAt[x];if(mask&avail)acceptSet(in|mask);}
   }else for(U v=avail;v;v&=v-1){
    const int j=tz(v),i=negAt[x^N[j]];
    if(i>j&&(avail>>i&1))acceptSet(in|(U(1)<<j)|(U(1)<<i));
   }
   return;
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
array<U,128> signedMask;
array<array<unsigned char,17>,128> signedPalette;
long long halfLeaves,halfReject;
void searchOther(U in,U other){
 ++halfLeaves;
 const int need=quota-pc(in);
 if(need<0||need>pc(other))return;
 vector<Cut> pairCuts;pairCuts.reserve(64);
 for(int y=0;y<128;y++){
  const int z=y^fixedRad;if(y>z)continue;
  const int base=pc(in&signedMask[y]),mateBase=pc(in&signedMask[z]);
  const U free=signedMask[y]&other;
  assert((signedMask[z]&other)==(fixedHalf?free:other^free));
  const int lo=max(0,need-pc(other^free)),hi=min(need,pc(free));
  unsigned ok=0;
  for(int n=lo;n<=hi;n++){
   const int a=signedPalette[y][base+n],b=signedPalette[z][mateBase+(fixedHalf?n:need-n)];
   if(a&&b&&((a!=b)==(fixedHalf^1)))ok|=1u<<(base+n);
  }
  if(!ok){++halfReject;return;}
  pairCuts.push_back({signedMask[y],int(ok)});
 }
 cut.swap(pairCuts);
 search(in,other);
 cut.swap(pairCuts);
}
void startWithHalf(U in,U avail,int posOpp){
 if(!fixedRad||oppRoom>4){search(in,avail);return;}
 U freeOpp=avail&oppMask,other=avail&~oppMask;
 int y=fixedHalf?negOddTarget:negTarget^negOddTarget;
 for(U z=in&oppMask;z;z&=z-1)y^=N[tz(z)];
 int wholeParity=fixedHalf?(chi(xr,fixedRad)<0):(k&1)^(chi(xr,fixedRad)<0);
 int par=wholeParity^(posOpp&1)^(pc(in&oppMask)&1);
 int bound=min(oppRoom-pc(in&oppMask),quota-pc(in));
 auto tail=[&](auto&& self,U fixed,U free,int n,int xr)->void{
  if(!n){if(!xr)searchOther(in|fixed,other);return;}
  if(pc(free)<n)return;
  if(n==1){
   int j=negAt[xr];if(j>=0&&(free>>j&1))searchOther(in|fixed|(U(1)<<j),other);
   return;
  }
  for(U bits=free;bits;bits&=bits-1){
   U b=bits&-bits;
   self(self,fixed|b,bits^b,n-1,xr^N[tz(b)]);
  }
 };
 for(int n=par;n<=bound;n+=2){
  const int totalOpp=pc(in&oppMask)+n;
  const int totalOdd=fixedHalf?totalOpp:quota-totalOpp;
  if(oddCountMask>>totalOdd&1)tail(tail,0,freeOpp,n,y);
 }
}
string positiveKey(){
 const int count=positive.size();
 if(count>4)return "";
 vector<int> q=positive;sort(q.begin(),q.end());
 string best;
 do{
  array<unsigned char,256> freq{};
  for(int j=0;j<7;j++){
   int c=((ex1>>j)&1)+2*((ex2>>j)&1)+4*((peak>>j)&1)+8*((fixedRad>>j)&1);
   int v=0;for(int i=0;i<count;i++)v|=((q[i]>>j)&1)<<i;
   ++freq[c*16+v];
  }
  string key(freq.begin(),freq.end());
  if(best.empty()||key<best)best=move(key);
 }while(next_permutation(q.begin(),q.end()));
 return best;
}
void configure(U avail,int posPaired){
 string key=positiveKey();
 if(!key.empty()&&!seenPositive.insert(key).second)return;
 int id=posID++;
 if(listPos){
  printf("positive-id=%d paired=%d points=",id,posPaired);
  for(auto x:positive)printf("%d,",x);
  puts("");return;
 }
 if(id%shardN!=shardI)return;
 negTarget=xr;for(int x:positive)negTarget^=x;
 int posOpp=0,posOdd=0;
 if(fixedRad){
  int v=0;
  for(int j=0;j<7;j++)v|=(popcount(unsigned(baseGram[j]&fixedRad))&1)<<j;
  if(chi(xr,fixedRad)<0)v^=xr;
  for(int x:positive){
   int h=chi(x,fixedRad)<0;
   if(h){v^=x;++posOdd;}
   if(h==fixedHalf)++posOpp;
  }
  negOddTarget=v;
  auto baselineAt=[](unsigned y){
   int sum=0;for(unsigned z=y;;z=(z-1)&y){sum^=basePhase[z];if(!z)return sum;}
  };
  unsigned allowed=0;
  const int flip=baselineAt(peak)^baselineAt(peak^fixedRad);
  for(int n=0;n<=quota;n++){
   if(((n+posOdd)&1)!=int(chi(xr,fixedRad)<0))continue;
   const int phaseDiff=flip^((quota>>1)&1)^(((quota+posOdd-n)>>1)&1);
   if(phaseDiff==(fixedHalf^1))allowed|=1u<<n;
  }
  if(!allowed)return;
  oddCountMask=allowed;
 }

 U fix=(U(1)<<npre)-1,init=bpre;
 if(init&~avail)return;
 for(npa=0;npa<=cap-posPaired;npa++){
  if(needJ>=0&&npa+posPaired!=needJ)continue;
  if(fixedRad){
   oppRoom=zeroHalf[fixedRad][fixedHalf]-posOpp-2*k-2*(weight-(60+3*TOTAL-SIZ))/3-4*(npa+posPaired);
   if(oppRoom<0)continue;
  }

  cut.clear();
  if(fixedRad)cut.push_back({oddMask,int(oddCountMask)});
  for(int y=0;y<128;y++){
   U mask=0;for(unsigned i=0;i<N.size();i++)if(chi(N[i],y)<0)mask|=U(1)<<i;
   int v=0;for(int x:positive)v+=chi(x,y);
   int ok=0;
   signedMask[y]=mask;
   for(int n=0;n<=quota;n++){
    signedPalette[y][n]=0;
    int T=-quota+2*n+v,z=2*A[y^peak]-6*T;
    if(((k-T)/2%2)==((quota&1)^(chi(xr,y)<0))&&(pal(z)||pal(-z))){
     ok|=1<<n;
     signedPalette[y][n]=pal(z)?1:2;
    }
   }
   if(mask||!(ok&1))cut.push_back({mask,ok});
  }
  startWithHalf(init,avail&~fix,posOpp);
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
 assert(argc==8);
 auto env=[](const char* name,int fallback){const char* s=getenv(name);return s?atoi(s):fallback;};
 allPins=env("R7_KEEP_ALL_PINS",0);
 fixedRad=env("R7_RAD",0);fixedHalf=env("R7_H",0);
 assert(0<=fixedRad&&fixedRad<128&&0<=fixedHalf&&fixedHalf<=1);
 listPos=env("R7_LIST_POS",0);modeP=env("R7_POS_QTY",-1);
 shardN=env("R7_POS_TOTAL",1);shardI=env("R7_POS_INDEX",0);
 npre=env("R7_NPRE",0);bpre=env("R7_BPRE",0);needJ=env("R7_OCC",-1);
 assert(shardN>0&&0<=shardI&&shardI<shardN&&0<=npre&&npre<=12&&0<=bpre&&bpre<(1<<npre));
 TOTAL=atoi(argv[1]);k=atoi(argv[2]);ex1=atoi(argv[3]);ex2=atoi(argv[4]);
 int s1=atoi(argv[5]),s2=atoi(argv[6]);
 cap=atoi(argv[7]);SIZ=ex2<0?9:10;
 if(SIZ==9)ex2=0;
 assert((TOTAL==11||TOTAL==13||TOTAL==15)&&k>=0&&k<=TOTAL&&cap>=0&&cap<=min(k,TOTAL-k));
 Row v{};v[0]=1;for(int i=0;i<7;i++)v[1<<i]=1;
 assert(ex1>0&&ex1<128&&!v[ex1]&&(s1==1||s1==-1));v[ex1]=s1;
 if(SIZ==10){assert(ex2>0&&ex2<128&&!v[ex2]&&(s2==1||s2==-1));v[ex2]=s2;}
 H(v);
 for(int i=0;i<128;i++)a[i]=(-v[i]+130)%3-1;
 A=a;H(A);
 if(*max_element(A.begin(),A.end())> -*min_element(A.begin(),A.end())){
  for(int& u:a)u=-u;
  for(int& u:A)u=-u;
 }
 peak=min_element(A.begin(),A.end())-A.begin();
 for(int r=1;r<128;r++)for(int x=0;x<128;x++)if(!a[x])++zeroHalf[r][chi(r,x)<0];
 vector<int>zeros;
 for(int x=0;x<128;x++)if(a[x]){
  ++weight;xr^=x;
  if(a[x]*chi(x,peak)==-1)N.push_back(x);else availablePos.push_back(x);
 }else if(!fixedRad||((chi(x,fixedRad)<0)!=fixedHalf))zeros.push_back(x);
 int n=N.size();
 N.insert(N.end(),zeros.begin(),zeros.end());availablePos.insert(availablePos.end(),zeros.begin(),zeros.end());
 assert(N.size()<=128&&weight%3==2*SIZ%3);
 auto low=[](int i){return i==128?~U(0):(U(1)<<i)-1;};
 Z=low(N.size())^low(n);
 negAt.fill(-1);for(unsigned i=0;i<N.size();i++)negAt[N[i]]=i;
 if(fixedRad)for(unsigned i=0;i<N.size();i++){
  const int h=chi(N[i],fixedRad)<0;
  if(h)oddMask|=U(1)<<i;
  if(h==fixedHalf)oppMask|=U(1)<<i;
 }

 for(int p=0;p<=k;p++){
  if(modeP>=0&&p!=modeP)continue;
  int x=2*A[peak]-6*(2*p-k);
  if(!pal(x)&&!pal(-x))continue;
  quota=k-p;if(!setupPhase())continue;seenPositive.clear();posID=0;
  choosePos(0,p,low(N.size()),0);
 }
 printf("total=%d size=%d k=%d e1=%d e2=%d signs=%d,%d weight=%d nodes=%lld scalar=%lld rank=%lld pins=%lld\n",TOTAL,SIZ,k,ex1,ex2,s1,s2,weight,nodes,scalar,rank6,pin);
 printf("early-rejected=%lld half-leaves=%lld half-reject=%lld\n",early,halfLeaves,halfReject);
 for(int p=0;p<=cap;p++)printf("p=%d budget=%lld means=%lld\n",p,pBudget[p],pMeans[p]);
 for(int x=0;x<129;x++)if(hist[x])printf("upper=%d count=%lld\n",x-64,hist[x]);
}
