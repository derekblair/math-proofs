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
const int m=15;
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
 int ko=17-p-k;
 auto special=[&](auto&& self,int at,int pairs,int blanks,int loss,int freeCorr)->bool{
  if(!pairs&&!blanks){
   return ordinary(loss,freeCorr);
  }
  int amount=pairs?4:1;
  for(int i=at;i<int(Z.size());i++){
   if(reserved[Z[i]])continue;
   reserved[Z[i]]=true;mod.push_back({Z[i],amount});
   bool last=pairs==1;
   bool ok=self(self,last?0:i+1,pairs-int(amount==4),blanks-int(amount==1),loss,freeCorr);
   mod.pop_back();reserved[Z[i]]=false;
   if(ok)return true;
  }
  return false;
 };
 for(int j=0;j<=min(ko,p-np);j++)for(int r=0;r<=p-np-j;r++){
  int remaining=upper-(2*k-12)-4*p-r;
  if(remaining>=0&&!(remaining&1)&&special(special,0,j,r,remaining/2,ko-j))return true;
 }
 return false;
}
void check(){
 ++slots;
 int xx=0;for(int x:chosen)xx^=x;
 if(xx)return;
 ++peaks;
 Row q{};
 for(int y=0;y<128;y++){
  int t=0;for(int x:chosen)t+=signAt[x]*chi(x,y);
  int z=2*A[y]-6*t;
  if(!pal(z)&&!pal(-z))return;
  q[y]=!pal(z);
 }
 ++scalar;
 if(qr(q)!=6)return;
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
 if(up<2*k-12+4*np)return;
 ++budget;
 vector<int>X;for(int x:chosen)if(a[x])X.push_back(x);
 for(int p=np;p<=17-k;p++)if(up>=2*k-12+4*p){
    ++pBudget[p];
    pMeans[p]+=meanScreen(sigma,q,X,up,p);
 }

}
void positive(int i,int todo){
 D cap{},lo{};
 int total=0, req=0;
 for(int u=0;u<7;u++){
  cap[u]=(k-3)/2-degP[u]-n0+degN[u];
  lo[u]=max(0,cap[u]-2);
  if(cap[u]<0||lo[u]>todo)return;
  total+=cap[u];req+=lo[u];
 }
 if(total<2*todo||req>3*todo)return;
 if(!todo){for(int u=0;u<7;u++)if(cap[u]&&cap[u]!=2)return;check();return;}
 if(todo<=2){
   int xr=0;for(int x:chosen)xr^=x;
   auto tryLast=[&](int x,int y){
    for(int u=0;u<7;u++){
     int b=cap[u]-(x>>u&1)-(y>>u&1);
     if(b&&b!=2)return;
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
  int x=pp[j];bool ok=true;
  for(int u=0;u<7;u++)if((x>>u&1)&&!cap[u]){ok=false;break;}
  if(!ok)continue;
  for(int u=0;u<7;u++)degP[u]+=x>>u&1;
  chosen.push_back(x);signAt[x]=a[x];
  positive(j+1,todo-1);
  chosen.pop_back();
  for(int u=0;u<7;u++)degP[u]-=x>>u&1;
 }
}

// Put the negative-character positions at the peak into nondecreasing
// column-pattern order. Every set has such an axis permutation.
set<vector<int>> negativeSets;
array<int,4> rows{};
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
void startPositivePairs(int from,int todo){
 if(!todo){positive(0,k-int(chosen.size()));return;}
 for(int i=from;i+todo<=int(zero.size());i++){
  int x=zero[i];
  if(find(chosen.begin(),chosen.end(),x)!=chosen.end())continue;
  chosen.push_back(x);signAt[x]=chi(x,127);
  for(int u=0;u<7;u++)degP[u]+=x>>u&1;
  startPositivePairs(i+1,todo-1);
  for(int u=0;u<7;u++)degP[u]-=x>>u&1;
  chosen.pop_back();
 }
}
void enumerate(){
 negativeSets.clear();columns(0,0);
 for(const auto& X:negativeSets){
  chosen=X;degN.fill(0);int j=0;
  for(int x:X){
   j+=int(a[x]==0);signAt[x]=-chi(x,127);
   for(int u=0;u<7;u++)degN[u]+=x>>u&1;
  }
  if(j<=np)startPositivePairs(0,np-j);
 }
}
int main(int argc,char** argv){
 assert(argc==3);int m=atoi(argv[1]),p=atoi(argv[2]);assert((m==7||m==9||m==11)&&p>=0&&p<=min(m,17-m));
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
   slots=peaks=scalar=rank6=pins=budget=lift=0;hist.fill(0);pBudget.fill(0);pMeans.fill(0);
   enumerate();
   printf("k=%d paired=%d n0=%d caps=%lld xor=%lld scalar=%lld rank=%lld pins=%lld budget=%lld lifts=%lld\n", k,np,n0,slots,peaks,scalar,rank6,pins,budget,lift);
   for(int i=0;i<129;i++)if(hist[i])printf("upper=%d count=%lld\n",i-64,hist[i]);
   for(int p=np;p<=17-k;p++)printf("totalPairs=%d budget=%lld means=%lld\n",p,pBudget[p],pMeans[p]);
   fflush(stdout);
  }
 }
}
