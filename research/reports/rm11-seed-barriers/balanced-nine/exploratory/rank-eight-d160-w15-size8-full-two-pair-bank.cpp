#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <vector>
#include <set>
using namespace std;
int chi(int x,int y){return 1-2*(popcount(unsigned(x&y))&1);}
bool pal(int a){return a==12||a==-4||a==-20||a==-36;}
using Row=array<int,128>;
using D=array<int,7>;
Row a{},A{};
D degN{},degP{};
vector<int> pp,pn,zero,chosen;
int k,np,n0;
bool equalPeaks;
bool restrictedTwo(){return k==13&&np==2;}
int shardIndex=0,shardCount=1;
long long bankCount,totalBank;
array<unsigned,128> sep,bad;
long long slots,peaks,scalar,rank6,pins,budget,lift;
array<long long,129> hist;
array<int,128> signAt;
void H(Row& a){for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){int b=a[x],c=a[x|d];a[x]=b+c;a[x|d]=b-c;}}
int qr(Row p){
 for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(x&d)p[x]^=p[x^d];
 for(unsigned x=0;x<128;x++)if(popcount(x)>2&&p[x])return -1;
 int r=0,R[7]={};
 for(int i=0;i<7;i++){
  int x=0;for(int j=0;j<7;j++)if(j!=i)x|=p[(1<<i)^(1<<j)]<<j;
  for(int j=6;j>=0;j--)if(x>>j&1){if(R[j])x^=R[j];else{R[j]=x;r++;break;}}
 }
 return r;
}
const int m=17;
array<long long,11> pBudget{},pMeans{};
bool meanScreen(const Row& sig,const Row& W,const vector<int>& X,int upper,int p){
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
 struct Cut{U neg;uint32_t allowed;int root;};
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
   uint32_t allowed=0;
   for(int n=0;n<=loss;n++){
    int mu=z-2*loss+4*n;
    if(mu>=-18&&mu<=6&&(6-mu)%4==0)allowed|=1u<<n;
   }
   if(!allowed)return false;
   U neg=0;
   for(size_t i=0;i<L.size();i++)if(W[L[i]^j]*outphase[y]*chi(L[i],y)<0)neg|=U(1)<<i;
   cuts.push_back({neg,allowed,z});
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
    int quality=1000;
    for(auto c:cuts){
     U b=c.neg&avail;int n=pc(c.neg&in),u=pc(b);
     int l=max(0,need-left+u),h=min(need,u);
     uint32_t mask=c.allowed&((1u<<(n+h+1))-1)&~((1u<<(n+l))-1);
     if(!mask)return false;
     l=countr_zero(mask)-n;h=31-countl_zero(mask)-n;
     if(!h)drop|=b;
     if(l==u)add|=b;
     if(l==need)drop|=avail^b;
     if(h==need-left+u)add|=avail^b;
     int score=8*(h-l)+min(u,left-u);
     if(0<u&&u<left&&score<quality){quality=score;best=2*u<=left?b:avail^b;}
    }
    if(add&drop)return false;
    if(add||drop){in|=add;avail&=~(add|drop);continue;}
    U b=best&-best;
    return self(self,in,avail^b)||self(self,in|b,avail^b);
   }
  };
  return rec(rec,0,(U(1)<<L.size())-1);
 };

 int ko=15-p-k;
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
  int remaining=upper-(2*k-8)-4*p-r;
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
D basePolar;
void preparePhase(){
 for(int y=0;y<128;y++){
  const int v=2*A[y]-6*(k-2*(n0&1));
  assert((v&15)==4||(v&15)==12);
  basePhase[y]=(v&15)==4;
 }
 for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(x&d)basePhase[x]^=basePhase[x^d];
 for(unsigned y=0;y<128;y++)if(popcount(y)>2)assert(!basePhase[y]);
 for(int i=0;i<7;i++){
  basePolar[i]=0;
  for(int j=0;j<7;j++)if(i!=j&&basePhase[(1<<i)^(1<<j)])basePolar[i]|=1<<j;
 }
}
bool fastPhase(Row& q){
 D gram=basePolar,delta{};
 int nzero=0;
 for(int x:chosen){
  nzero+=signAt[x]<0;
  for(unsigned u=x;u;u&=u-1){
   const int i=countr_zero(u);
   gram[i]^=(x^(1<<i));
   delta[i]+=signAt[x];
  }
 }
 if(restrictedTwo())for(int x:gram)if(popcount(unsigned(x))&1)return false;
 int r=0,R[7]={};
 for(int x:gram)for(int j=6;j>=0;j--)if(x>>j&1){if(R[j])x^=R[j];else{R[j]=x;++r;break;}}
 bool audit=(slots&4095)==1;
 if(r!=6&&!audit)return false;
 q[0]=basePhase[0]^((nzero>>1)&1);
 int lin=0;
 for(int i=0;i<7;i++){
  assert(!(delta[i]&1));
  lin|=(basePhase[1<<i]^((delta[i]&2)!=0))<<i;
 }
 for(unsigned y=1;y<128;y++){
  const int i=countr_zero(y),z=y&(y-1);
  q[y]=q[z]^((lin>>i)&1)^(popcount(unsigned(gram[i]&z))&1);
 }
 if(audit){
  for(int y=0;y<128;y++){
   int t=0;for(int x:chosen)t+=signAt[x]*chi(x,y);
   int z=2*A[y]-6*t;assert(pal(z)||pal(-z));assert(q[y]==!pal(z));
  }
  assert(qr(q)==r);
 }
 return r==6;
}
void check(){
 ++slots;
 int xx=0;for(int x:chosen)xx^=x;
 if(xx)return;
 ++peaks;
 Row q{};
 ++scalar; // The caller tested all 128 cardinality cuts exactly.
 if(!fastPhase(q))return;
 ++rank6;
 for(int& x:q)x=1-2*x;
 const Row sigma=q;
 H(q);
 for(int x:chosen){
  if(q[x]&&q[x]!=16*signAt[x])return;
  if(!a[x]&&!q[x])return;
 }
 ++pins;

 int up=0;
 for(int x=0;x<128;x++)if(!q[x]&&!a[x])++up;
 for(int x:chosen)if(!q[x])--up;
 ++hist[up+64];
 if(up<2*k-8+4*np)return;
 ++budget;
 vector<int>X;for(int x:chosen)if(a[x])X.push_back(x);
 for(int p=np;p<=15-k;p++)if(up>=2*k-8+4*p){
    ++pBudget[p];
    pMeans[p]+=meanScreen(sigma,q,X,up,p);
 }

}

using U=__uint128_t;
static constexpr int GSIZE=24, GROUPS=5;
array<U,GROUPS> current,ones,guard,low,high;
array<array<U,GROUPS>,128> crossing;
void initCuts(){
 ones.fill(0);guard.fill(0);low.fill(0);high.fill(0);
 for(auto& x:crossing)x.fill(0);
 int i=0;
 for(int toggle=0;toggle<128;toggle++)if(popcount(unsigned(toggle))>=2){
  int y=127^toggle,g=i/GSIZE,b=5*(i%GSIZE);i++;
  U slot=U(1)<<b;
  ones[g]|=slot;guard[g]|=slot<<4;
  int l=16,h=-1;
  for(int n=n0%2;n<=k;n+=2){
   int v=2*A[y]-6*(k-2*n);
   if(pal(v)||pal(-v)){l=min(l,n);h=max(h,n);}
  }
  assert(0<=l&&l<=h&&h<=15);
  low[g]|=slot*l;high[g]|=slot*h;
  for(int x=0;x<128;x++)if(chi(x,toggle)<0)crossing[x][g]|=slot;
 }
 assert(i==120);
}
bool packedOk(int remaining,int x=0,int y=0){
 for(int g=0;g<GROUPS;g++){
  U z=current[g]+crossing[x][g]+crossing[y][g];
  if(((guard[g]+high[g]-z)&guard[g])!=guard[g])return false;
  if(((guard[g]+z+ones[g]*remaining-low[g])&guard[g])!=guard[g])return false;
 }
 return true;
}
void addPos(int x){for(int g=0;g<GROUPS;g++)current[g]+=crossing[x][g];}
void dropPos(int x){for(int g=0;g<GROUPS;g++)current[g]-=crossing[x][g];}
void positive(int i,int todo,unsigned active){
 if(!packedOk(todo))return;
 D cap{},lo{};
 int total=0, req=0;
 for(int u=0;u<7;u++){
  cap[u]=(k-3)/2-degP[u]-n0+degN[u];
  lo[u]=max(0,cap[u]-(equalPeaks?0:2));
  if(cap[u]<0||lo[u]>todo)return;
  total+=cap[u];req+=lo[u];
 }
 if(total<2*todo||req>3*todo)return;
 if(!todo){for(int u=0;u<7;u++)if(cap[u]&&(equalPeaks||cap[u]!=2))return;check();return;}
 if(todo<=2){
   int xr=0;for(int x:chosen)xr^=x;
   auto tryLast=[&](int x,int y){
    if((bad[x]&active)||(todo==2&&(bad[y]&active&~sep[x]))||!packedOk(0,x,y))return;
    for(int u=0;u<7;u++){
     int b=cap[u]-(x>>u&1)-(y>>u&1);
     if(b&&(equalPeaks||b!=2))return;
    }
    chosen.push_back(x);signAt[x]=a[x];
    if(todo==2){chosen.push_back(y);signAt[y]=a[y];}
    check();
    if(todo==2)chosen.pop_back();
    chosen.pop_back();
   };
   if(todo==1){
    if(binary_search(pp.begin()+i,pp.end(),xr))tryLast(xr,0);
   }else for(int j=i;j+1<int(pp.size());j++){
    int x=pp[j],y=x^xr;
    if(y>x&&binary_search(pp.begin()+j+1,pp.end(),y))tryLast(x,y);
   }
   return;
 }
 for(int j=i;j+todo<=int(pp.size());j++){
  int x=pp[j];if(bad[x]&active)continue;bool ok=true;
  for(int u=0;u<7;u++)if((x>>u&1)&&!cap[u]){ok=false;break;}
  if(!ok)continue;
  for(int u=0;u<7;u++)degP[u]+=x>>u&1;
  chosen.push_back(x);signAt[x]=a[x];
  addPos(x);positive(j+1,todo-1,active&~sep[x]);dropPos(x);
  chosen.pop_back();
  for(int u=0;u<7;u++)degP[u]-=x>>u&1;
 }
}

// Put the negative-character positions at the peak into nondecreasing
// column-pattern order. Every set has such an axis permutation.
set<vector<int>> negativeSets;
array<int,6> rows{};
void columns(int col,int floor){
 if(col==7){
  vector<int>X;
  for(int i=0;i<n0;i++){
   int x=rows[i],u=a[x]*chi(x,127);
   if(u>0)return;
   X.push_back(x);
  }
  sort(X.begin(),X.end());
  if(adjacent_find(X.begin(),X.end())!=X.end())return;
  negativeSets.insert(X);return;
 }
 for(int b=floor;b<(1<<n0);b++){
  for(int i=0;i<n0;i++)rows[i]|=(b>>i&1)<<col;
  columns(col+1,b);
  for(int i=0;i<n0;i++)rows[i]&=~(1<<col);
 }
}

array<uint64_t,128> negPos;
array<unsigned,128> allowedCounts;
long long cspNodes;
void cspPositive(int required){
 struct Cut {uint64_t mask;unsigned dst;};
 vector<Cut> cuts;
 for(int y=0;y<128;y++){
  int n=0;
  for(int x:chosen)n+=int(signAt[x]*chi(x,127^y)<0);
  unsigned c=allowedCounts[y]>>n;
  if(!c)return;
  cuts.push_back({negPos[y],c});
 }
 sort(cuts.begin(),cuts.end(),[&](Cut x,Cut y){return (popcount(x.dst)<popcount(y.dst));});
 int target=0, targetOdd=0;for(int x:chosen){target^=x;if(popcount(unsigned(x))&1)targetOdd^=x;}
 array<int,128> index;index.fill(-1);
 for(unsigned i=0;i<pp.size();i++)index[pp[i]]=i;
 auto accept=[&](uint64_t in){
  if(restrictedTwo()){
   int x=targetOdd;
   for(auto u=in;u;u&=u-1){int p=pp[countr_zero(u)];if(popcount(unsigned(p))&1)x^=p;}
   if(x)return;
  }
  for(auto c:cuts)if(!(c.dst>>popcount(in&c.mask)&1))return;
  size_t n=chosen.size();
  for(auto b=in;b;b&=b-1){int x=pp[countr_zero(b)];chosen.push_back(x);signAt[x]=a[x];}
  check();chosen.resize(n);
 };
 auto dfs=[&](auto&& self,uint64_t in,uint64_t avail)->void{
  ++cspNodes;
  for(;;){
   const int need=required-popcount(in),left=popcount(avail);
   if(need<0||need>left)return;
   if(!need||need==left){accept(need?in|avail:in);return;}
   if(need<=2){
    int x=target;
    for(auto u=in;u;u&=u-1)x^=pp[countr_zero(u)];
    if(need==1){
     int i=index[x];if(i>=0&&(avail>>i&1))accept(in|(1ull<<i));
    }else for(auto u=avail;u;u&=u-1){
     int j=countr_zero(u),i=index[x^pp[j]];
     if(i>j&&(avail>>i&1))accept(in|(1ull<<i)|(1ull<<j));
    }
    return;
   }
   uint64_t add=0,drop=0,best=avail;int scoreBest=1000;
   for(auto c:cuts){
    const uint64_t mat=c.mask&avail;
    const int fixed=popcount(c.mask&in),u=popcount(mat);
    int lo=max(0,need-left+u),hi=min(need,u);
    unsigned ok=c.dst&((1u<<(fixed+hi+1))-1)&~((1u<<(fixed+lo))-1);
    if(!ok)return;
    lo=countr_zero(ok)-fixed;hi=31-countl_zero(ok)-fixed;
    if(!hi)drop|=mat;
    if(lo==u)add|=mat;
    if(lo==need)drop|=avail^mat;
    if(hi==need-left+u)add|=avail^mat;
    const int score=8*(hi-lo)+min(u,left-u);
    if(0<u&&u<left&&score<scoreBest){scoreBest=score;best=2*u<=left?mat:avail^mat;}
   }
   if(add&drop)return;
   if(add||drop){in|=add;avail&=~(add|drop);continue;}
   uint64_t b=best&-best;
   self(self,in,avail^b);self(self,in|b,avail^b);return;
  }
 };
 assert(pp.size()<64);
 dfs(dfs,0,(1ull<<pp.size())-1);
}
void startPositivePairs(int from,int todo,unsigned active){
 if(!packedOk(k-int(chosen.size())))return;
 if(!todo){cspPositive(k-int(chosen.size()));return;}
 int capTotal=0, minUse=0;
 for(int u=0;u<7;u++){
  int cap=(k-3)/2-degP[u]-n0+degN[u];
  if(cap<0)return;
  capTotal+=cap;
  minUse+=max(0,cap-(equalPeaks?0:2));
 }
 const int ordinary=k-int(chosen.size())-todo;
 assert(ordinary>=0);
 if(capTotal<todo+2*ordinary||minUse>7*todo+3*ordinary)return;
 for(int i=from;i+todo<=int(zero.size());i++){
  int x=zero[i];
  if(restrictedTwo()&&!(popcount(unsigned(x))&1))continue;
  if(bad[x]&active)continue;
  if(find(chosen.begin(),chosen.end(),x)!=chosen.end())continue;
  bool fits=true;
  for(int u=0;u<7;u++)if((x>>u&1)&&degP[u]+n0-degN[u]==(k-3)/2){fits=false;break;}
  if(!fits)continue;
  chosen.push_back(x);signAt[x]=chi(x,127);
  for(int u=0;u<7;u++)degP[u]+=x>>u&1;
  addPos(x);startPositivePairs(i+1,todo-1,active&~sep[x]);dropPos(x);
  for(int u=0;u<7;u++)degP[u]-=x>>u&1;
  chosen.pop_back();
 }
}

void ordinaryNegativeSets(){
 vector<int> allowed=pn;allowed.insert(allowed.end(),zero.begin(),zero.end());sort(allowed.begin(),allowed.end());
 vector<int> X;
 auto rec=[&](auto&& self,int at,int numPair,int degree)->void{
  const int n=int(X.size());
  if(n==n0){
   int jp=np-numPair,u=k-n0-jp;
   if(u<0||degree<2*u+jp||degree>3*u+7*jp)return;
   array<int,7> col{};
   for(int v=0;v<7;v++)for(int i=0;i<n0;i++)col[v]|=(X[i]>>v&1)<<i;
   sort(col.begin(),col.end());
   vector<int> normal(n0);
   for(int i=0;i<n0;i++)for(int v=0;v<7;v++)normal[i]|=(col[v]>>i&1)<<v;
   sort(normal.begin(),normal.end());
   negativeSets.insert(move(normal));
   return;
  }
  for(int j=at;j+n0-n<=int(allowed.size());j++){
   int x=allowed[j],p=numPair+int(!a[x]),d=degree+popcount(unsigned(x));
   if(p>np||d>3*(k-n0)+4*(np-p))continue;
   X.push_back(x);self(self,j+1,p,d);X.pop_back();
  }
 };
 rec(rec,0,0,0);
}
void pairedBank(){
 int chosenCase=getenv("R7_CASE")?atoi(getenv("R7_CASE")):-1,reg=0;
 bankCount=0;totalBank=0;
 for(int z:{2,127})for(int g:{-1,1})for(int h:{-1,1}){
  if(z==2&&g>h)continue;
  const int tag=reg++;
  if(chosenCase>=0&&tag!=chosenCase)continue;
  const int need=n0-(g<0)-(h<0),left=k-n0-(g>0)-(h>0);
  assert(need>=0&&left>=0);
  vector<int> idx[4];
  for(int i=0;i<7;i++)idx[(i==0)+2*(z>>i&1)].push_back(i);
  set<vector<int>> bank;
  vector<int> X;
  auto build=[&](auto&& self,int at,int count,int d)->void{
   if(!count){
    if(equalPeaks&&(d<2*left||d>3*left))return;
    vector<int> row(need);
    for(const auto& v:idx){
     vector<int> cyc;
     for(int j:v){
      int m=0;for(int i=0;i<need;i++)m|=(X[i]>>j&1)<<i;
      cyc.push_back(m);
     }
     sort(cyc.begin(),cyc.end());
     for(unsigned j=0;j<v.size();j++)for(int i=0;i<need;i++)row[i]|=(cyc[j]>>i&1)<<v[j];
    }
    sort(row.begin(),row.end());bank.insert(move(row));return;
   }
   for(int j=at;j+count<=int(pn.size());j++){
    X.push_back(pn[j]);self(self,j+1,count-1,d+popcount(unsigned(pn[j])));X.pop_back();
   }
  };
  build(build,0,need,-g-h*popcount(unsigned(z)));
  totalBank+=bank.size();
  for(const auto& X:bank){
   ++bankCount;
   chosen=X;chosen.push_back(1);chosen.push_back(z);degN.fill(0);degP.fill(0);
   for(int i=0;i<GROUPS;i++)current[i]=ones[i]*n0;
   for(int x:X){signAt[x]=-chi(x,127);dropPos(x);for(int j=0;j<7;j++)degN[j]+=x>>j&1;}
   for(auto [x,t]:{pair{1,g},pair{z,h}}){
    signAt[x]=t*chi(x,127);
    if(t<0){dropPos(x);for(int j=0;j<7;j++)degN[j]+=x>>j&1;}
    else{addPos(x);for(int j=0;j<7;j++)degP[j]+=x>>j&1;}
   }
   if(!packedOk(left))continue;
   int mn=0,mx=0;bool ok=true;
   for(int j=0;j<7;j++){
    const int u=(k-3)/2-degP[j]-n0+degN[j];
    const int l=max(0,u-(equalPeaks?0:2));
    if(u<0||l>left){ok=false;break;}
    mn+=l;mx+=min(u,left);
   }
   if(!ok||mn>3*left||mx<2*left)continue;
   cspPositive(left);
  }
 }
 assert(reg==7);
}
void enumerate(){
 preparePhase();initCuts();negativeSets.clear();cspNodes=0;
 for(int y=0;y<128;y++){
  negPos[y]=0;allowedCounts[y]=0;
  for(size_t i=0;i<pp.size();i++)if(chi(pp[i],y)<0)negPos[y]|=1ull<<i;
  for(int n=n0%2;n<=k;n+=2){
   if(equalPeaks&&popcount(unsigned(y))<=1&&n!=n0)continue;
   int v=2*A[127^y]-6*(k-2*n);
   const int pv=2*A[127]-6*(k-2*n0);
   if(restrictedTwo()&&y==127&&pal(v)==pal(pv))continue;
   if(pal(v)||pal(-v))allowedCounts[y]|=1u<<n;
  }
 }
 if(restrictedTwo()){pairedBank();return;}
 if(equalPeaks&&n0>=5)ordinaryNegativeSets();else columns(0,0);
 totalBank=negativeSets.size();bankCount=0;
 for(const auto& X:negativeSets){
  uint64_t code=0;
  for(auto x:X)code=(code<<7)|x;
  code^=code>>23;code*=0x9e3779b97f4a7c15ull;code^=code>>29;
  if(int(code%shardCount)!=shardIndex)continue;
  ++bankCount;
  if(restrictedTwo()&&any_of(X.begin(),X.end(),[&](int x){return !a[x]&&!(popcount(unsigned(x))&1);}))continue;
  chosen=X;degN.fill(0);int j=0;
  for(int g=0;g<GROUPS;g++)current[g]=ones[g]*n0;
  for(int x:X){
   j+=int(a[x]==0);signAt[x]=-chi(x,127);dropPos(x);
   for(int u=0;u<7;u++)degN[u]+=x>>u&1;
  }
  unsigned active=(1u<<21)-1;for(int x:X)active&=~sep[x];
  if(j<=np)startPositivePairs(0,np-j,active);
 }
}
int main(int argc,char** argv){
 if(getenv("R7_COUNT"))shardCount=atoi(getenv("R7_COUNT"));
 if(getenv("R7_INDEX"))shardIndex=atoi(getenv("R7_INDEX"));
 assert(shardCount>0&&shardIndex>=0&&shardIndex<shardCount);
 assert(argc==3||argc==4);int m=atoi(argv[1]),p=atoi(argv[2]);assert((m==7||m==9||m==11||m==13||m==15)&&p>=0&&p<=min(m,15-m));
 for(int x=0;x<128;x++){
  int id=0;
  for(int hi=1;hi<7;hi++)for(int lo=0;lo<hi;lo++,id++){
   if(((x>>hi)^(x>>lo))&1)sep[x]|=1u<<id;
   if((x>>hi&1)&&!(x>>lo&1))bad[x]|=1u<<id;
  }
  assert(id==21);
 }
 for(int x=0;x<128;x++){
  int z=8-2*popcount(unsigned(x));
  a[x]=A[x]=(z%3+4)%3-1;
  int s=a[x]*chi(x,127);
  if(s==1)pp.push_back(x);
  else if(s==-1)pn.push_back(x);
  else zero.push_back(x);
 }
 H(A);
 {
  k=m;np=p;
  for(n0=(m-7)/2;n0<=(m-3)/2;n0+=2){
   if(argc==4&&n0!=atoi(argv[3]))continue;
   equalPeaks=(n0==(m-3)/2);
   slots=peaks=scalar=rank6=pins=budget=lift=0;hist.fill(0);pBudget.fill(0);pMeans.fill(0);
   enumerate();
   printf("shard=%d/%d bank=%lld/%lld cspNodes=%lld\n",shardIndex,shardCount,bankCount,totalBank,cspNodes);
   printf("k=%d paired=%d n0=%d caps=%lld xor=%lld scalar=%lld rank=%lld pins=%lld budget=%lld lifts=%lld\n", k,np,n0,slots,peaks,scalar,rank6,pins,budget,lift);
   for(int i=0;i<129;i++)if(hist[i])printf("upper=%d count=%lld\n",i-64,hist[i]);
   for(int p=np;p<=15-k;p++)printf("totalPairs=%d budget=%lld means=%lld\n",p,pBudget[p],pMeans[p]);
   fflush(stdout);
  }
 }
}
