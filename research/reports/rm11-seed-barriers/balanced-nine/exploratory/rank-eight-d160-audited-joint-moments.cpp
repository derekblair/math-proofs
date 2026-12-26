#include <set>
#include <string>
#include <cstdint>
#include <cstdlib>
#include <array>
#include <bit>
#include <bitset>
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
int ex1,ex2,ex3,ex4,ex5,ex6,ex7,ex8,peak,quota,weight,k,npa,xr,cap,SIZ,TOTAL;
array<int,128> negAt;
int negTarget;
int listPos,posID,modeP,shardN=1,shardI=0,npre=0,bpre=0,needJ=-1;
set<string> seenPositive;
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
  // For each ordered palette pair with mean mu, o+h=(6-mu)/4.
  const int J=m+hTarget;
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
  // All ordinary sites are on one radical half, so their characters
  // restricted to the chosen 64 dual representatives are orthogonal.
  // An occupied root zero changes sign; a selected ordinary site adds
  // a coefficient of magnitude two. Outphase cancels in the square.
  int rootMeanEnergy=0;
  for(const auto &c:cuts)rootMeanEnergy+=c.root*c.root;
  assert(rootMeanEnergy%64==0);
  auto rec=[&](auto&& self,U in,U avail)->bool{
   for(;;){
    int need=loss-pc(in),left=pc(avail),corr=pc(in&ordinarySites);
    if(need<0||need>left||corr>freeCorr)return false;
    if(!need||need==left){
     if(need)in|=avail;
     if(pc(in&ordinarySites)>freeCorr)return false;
     int lo=0,hi=0,enLo=0,enHi=0,js=0;
     bitset<129> occ;occ.set(0);
     for(auto c:cuts){
      const int n=pc(c.neg&in);
      if(!(c.allowed>>n&1))return false;
      int mu=c.root-2*loss+4*n;
      js+=(6-mu)/4;
      bitset<129> next;
      const auto bit=1u<<n;
      if(c.optionalZero&bit)next|=occ;
      if((c.possibleOne&bit)&&mu!=-6)next|=occ<<1;
      if(c.possibleTwo&bit)next|=occ<<2;
      occ=next;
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
     return hi>=m&&enHi>=hTarget&&js==J&&occ.test(m);
    }
    U add=0,drop=(corr==freeCorr?avail&ordinarySites:0),best=avail;
    const int corrMin=corr+max(0,need-pc(avail&~ordinarySites));
    const int corrMax=min(freeCorr,corr+min(need,pc(avail&ordinarySites)));
    if(corrMin>corrMax)return false;
    int quality=1000, occLo=0,occHi=0,enLo=0,enHi=0;
    int meanLo=0,meanHi=0,jLo=0,jHi=0;
    constexpr array<int,3> slopes={3,6,9};
    array<int,3> jointLo{},jointHi{};
    array<uint32_t,64> masks{};int ci=0;
    for(auto c:cuts){
     U b=c.neg&avail;int n=pc(c.neg&in),u=pc(b);
     int l=max(0,need-left+u),h=min(need,u);
     uint32_t mask=c.allowed&((1u<<(n+h+1))-1)&~((1u<<(n+l))-1);
     if(!mask)return false;
     masks[ci++]=mask;
     int minimum=INT_MAX,maximum=0,smallJ=INT_MAX,largeJ=0;
     array<int,3> smallest={INT_MAX,INT_MAX,INT_MAX},largest={INT_MIN,INT_MIN,INT_MIN};
     for(uint32_t z=mask;z;z&=z-1){
      int mu=c.root-2*loss+4*countr_zero(z),v=mu*mu,j=(6-mu)/4;
      minimum=min(minimum,v);maximum=max(maximum,v);
      smallJ=min(smallJ,j);largeJ=max(largeJ,j);
      for(int h=0;h<3;h++){
       int value=j*(j-slopes[h]);
       smallest[h]=min(smallest[h],value);largest[h]=max(largest[h],value);
      }
     }
     meanLo+=minimum;meanHi+=maximum;
     jLo+=smallJ;jHi+=largeJ;
     for(int h=0;h<3;h++){jointLo[h]+=smallest[h];jointHi[h]+=largest[h];}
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
    if(J<jLo||jHi<J)return false;
    bool moment=false;
    for(int c=corrMin;c<=corrMax;c++){
     const int E=rootMeanEnergy+256*c;
     if(E<meanLo||E>meanHi)continue;
     const int square=E-36*64+48*J;
     if(square<0||square%16)continue;
     bool joint=true;
     for(int h=0;h<3;h++)
      if(square/16-slopes[h]*J<jointLo[h]||square/16-slopes[h]*J>jointHi[h])joint=false;
     if(joint)moment=true;
    }
    if(!moment)return false;
    if(!add&&!drop&&left>=8){
     // For a pair of cuts split the free points by their two membership bits.
     // Given i and j selected inside each cut, x selected in their intersection
     // determines all four cell counts. Test existence of this integer x.
     array<int,64> order{};for(int z=0;z<ci;z++)order[z]=z;
     const int sz=min(12,ci);
     partial_sort(order.begin(),order.begin()+sz,order.begin()+ci,[&](int a,int b){
      return popcount(masks[a])<popcount(masks[b]);
     });
     for(int u=0;u<sz;u++)for(int v=u+1;v<sz;v++){
      const int a=order[u],b=order[v];
      const U C=cuts[a].neg&avail,D=cuts[b].neg&avail;
      const int n=pc(cuts[a].neg&in),m=pc(cuts[b].neg&in);
      const int c11=pc(C&D),c10=pc(C&~D),c01=pc(D&~C),c00=left-c11-c10-c01;
      uint32_t am=0,bm=0;
      for(uint32_t x=masks[a];x;x&=x-1)for(uint32_t y=masks[b];y;y&=y-1){
       int i=countr_zero(x)-n,j=countr_zero(y)-m;
       int lo=max({0,i-c10,j-c01,i+j-need});
       int hi=min({c11,i,j,c00+i+j-need});
       if(lo<=hi){am|=x&-x;bm|=y&-y;}
      }
      if(!am||!bm)return false;
      masks[a]=am;masks[b]=bm;
     }
     for(int z=0;z<sz;z++){
      auto c=cuts[order[z]];U b=c.neg&avail;int n=pc(c.neg&in),u=pc(b);uint32_t mask=masks[order[z]];
      int l=countr_zero(mask)-n,h=31-countl_zero(mask)-n;
      if(!h)drop|=b;
      if(l==u)add|=b;
      if(l==need)drop|=avail^b;
      if(h==need-left+u)add|=avail^b;
      const int score=8*(h-l)+min(u,left-u);
      if(0<u&&u<left&&score<quality){quality=score;best=2*u<=left?b:avail^b;}
     }
    }
    if(add&drop)return false;
    if(add||drop){in|=add;avail&=~(add|drop);continue;}
    U b=best&-best;
    return self(self,in,avail^b)||self(self,in|b,avail^b);
   }
  };
  const char *prefixSize=getenv("R7_OPP_NPRE"), *prefixBits=getenv("R7_OPP_BPRE");
  const int n=prefixSize?atoi(prefixSize):0, bits=prefixBits?atoi(prefixBits):0;
  assert(0<=n&&n<=8&&0<=bits&&bits<(1<<n));
  assert(P.size()+n<=L.size());
  U fixed=((U(1)<<n)-1)<<P.size();
  return rec(rec,U(bits)<<P.size(),((U(1)<<L.size())-1)&~fixed);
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
 for(const auto& c:cut)if(!(c.mask>>pc(c.p&in)&1))return;
 result(in);
}
void search(U in,U avail){
 ++nodes;
 for(;;){
  int need=quota-pc(in),left=pc(avail);
  if(need<0||need>left||pc(in&Z)>npa||pc((avail|in)&Z)<npa)return;
  if(need<0||need>left||pc(in&Z)>npa||pc((in|avail)&Z)<npa)return;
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
string positiveKey(){
 const int count=positive.size();
 if(count>4)return "";
 vector<int> q=positive;sort(q.begin(),q.end());
 string best;
 do{
  // The permutation must fix EVERY signed extra site and the chosen peak.
  // Sorted coordinate patterns encode the complete multiset, not a hash.
  array<uint16_t,7> pattern{};
  for(int j=0;j<7;j++){
   int c=((ex1>>j)&1)+2*((ex2>>j)&1)+4*((peak>>j)&1)+8*((ex3>>j)&1)+16*((ex4>>j)&1)+32*((ex5>>j)&1)
        +64*((ex6>>j)&1)+128*((ex7>>j)&1)+256*((ex8>>j)&1);
   int v=0;for(int i=0;i<count;i++)v|=((q[i]>>j)&1)<<i;
   pattern[j]=uint16_t(c*16+v);
  }
  sort(pattern.begin(),pattern.end());
  string key(reinterpret_cast<const char*>(pattern.data()),sizeof(pattern));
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
 U fix=(U(1)<<npre)-1,init=bpre;
 if(init&~avail)return;
 for(npa=0;npa<=cap-posPaired;npa++){
  if(needJ>=0&&npa+posPaired!=needJ)continue;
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
  search(init,avail&~fix);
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
 assert(argc==8||argc==10||argc==12||argc==14||argc==16||argc==18||argc==20);
 auto env=[](const char* name,int fallback){const char* s=getenv(name);return s?atoi(s):fallback;};
 allPins=env("R7_KEEP_ALL_PINS",0);
 listPos=env("R7_LIST_POS",0);modeP=env("R7_POS_QTY",-1);
 shardN=env("R7_POS_TOTAL",1);shardI=env("R7_POS_INDEX",0);
 npre=env("R7_NPRE",0);bpre=env("R7_BPRE",0);needJ=env("R7_OCC",-1);
 assert(shardN>0&&0<=shardI&&shardI<shardN&&0<=npre&&npre<=12&&0<=bpre&&bpre<(1<<npre));
 TOTAL=atoi(argv[1]);k=atoi(argv[2]);ex1=atoi(argv[3]);ex2=atoi(argv[4]);
 int s1=atoi(argv[5]),s2=atoi(argv[6]);
 cap=atoi(argv[7]);SIZ=ex2<0?9:10;
 if(argc>=10){assert(SIZ==10);SIZ=11;ex3=atoi(argv[8]);}
 if(argc>=12){SIZ=12;ex4=atoi(argv[10]);}
 if(argc>=14){SIZ=13;ex5=atoi(argv[12]);}
 if(argc>=16)SIZ=14;
 if(argc>=18)SIZ=15;
 if(argc==20)SIZ=16;
 if(SIZ==9)ex2=0;
 assert((TOTAL==1||TOTAL==3||TOTAL==5||TOTAL==7||TOTAL==9||TOTAL==11||TOTAL==13||TOTAL==15)&&k>=0&&k<=TOTAL&&cap>=0&&cap<=min(k,TOTAL-k));
 Row v{};v[0]=1;for(int i=0;i<7;i++)v[1<<i]=1;
 assert(ex1>0&&ex1<128&&!v[ex1]&&(s1==1||s1==-1));v[ex1]=s1;
 if(SIZ>=10){assert(ex2>0&&ex2<128&&!v[ex2]&&(s2==1||s2==-1));v[ex2]=s2;}
 if(SIZ>=11){int s3=atoi(argv[9]);assert(ex3>0&&ex3<128&&!v[ex3]&&(s3==1||s3==-1));v[ex3]=s3;}
 if(SIZ>=12){int s4=atoi(argv[11]);assert(ex4>0&&ex4<128&&!v[ex4]&&(s4==1||s4==-1));v[ex4]=s4;}
 if(SIZ>=13){int s5=atoi(argv[13]);assert(ex5>0&&ex5<128&&!v[ex5]&&(s5==1||s5==-1));v[ex5]=s5;}
 if(SIZ>=14){ex6=atoi(argv[14]);int s6=atoi(argv[15]);assert(ex6>0&&ex6<128&&!v[ex6]&&(s6==1||s6==-1));v[ex6]=s6;}
 if(SIZ>=15){ex7=atoi(argv[16]);int s7=atoi(argv[17]);assert(ex7>0&&ex7<128&&!v[ex7]&&(s7==1||s7==-1));v[ex7]=s7;}
 if(SIZ==16){ex8=atoi(argv[18]);int s8=atoi(argv[19]);assert(ex8>0&&ex8<128&&!v[ex8]&&(s8==1||s8==-1));v[ex8]=s8;}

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
 }else zeros.push_back(x);
 int n=N.size();
 N.insert(N.end(),zeros.begin(),zeros.end());availablePos.insert(availablePos.end(),zeros.begin(),zeros.end());
 assert(N.size()<=128&&weight%3==2*SIZ%3);
 auto low=[](int i){return i==128?~U(0):(U(1)<<i)-1;};
 Z=low(N.size())^low(n);
 negAt.fill(-1);for(unsigned i=0;i<N.size();i++)negAt[N[i]]=i;
 for(int p=0;p<=k;p++){
  if(modeP>=0&&p!=modeP)continue;
  int x=2*A[peak]-6*(2*p-k);
  if(!pal(x)&&!pal(-x))continue;
  quota=k-p;if(!setupPhase())continue;seenPositive.clear();posID=0;
  choosePos(0,p,low(N.size()),0);
 }
 printf("total=%d size=%d k=%d e1=%d e2=%d signs=%d,%d weight=%d nodes=%lld scalar=%lld rank=%lld pins=%lld\n",TOTAL,SIZ,k,ex1,ex2,s1,s2,weight,nodes,scalar,rank6,pin);
 printf("early-rejected=%lld e3=%d e4=%d\n",early,ex3,ex4);
 for(int p=0;p<=cap;p++)printf("p=%d budget=%lld means=%lld\n",p,pBudget[p],pMeans[p]);
 for(int x=0;x<129;x++)if(hist[x])printf("upper=%d count=%lld\n",x-64,hist[x]);
}
