#include <cstdint>
#include <cstdlib>
#include <array>
#include <bit>
#include <cstdio>
#include <vector>
#include <set>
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
int e,peak,pos,quota,weight,k,npa;
U Z;
vector<int>N,positive,availablePos;
set<array<int,16>> positiveOrbits;
array<long long,3> pBudget,pMeans;
const int m=18;
struct Cut{U p;int mask;};
vector<Cut> cut;
long long nodes,scalar,rank6,pin,budget,means;
array<long long,129> hist;
bool meanScreen(const Row& sig,const Row& W,const vector<int>& X,int upper,int p,int smallpaired){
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
 auto leaf=[&](){
  int lo=0,hi=0;
  for(int y:ys){
   int z=root[y];
   for(auto [x,amount]:mod)z-=amount*(W[x^j]/16)*chi(x,y);
   int mu=z*outphase[y];
   if(mu>6||mu<-18||(6-mu)%4)return false;
   // Minimal/maximal number of nonzero mod-3 entries in a
   // pair, given only its signed mean.
   switch(mu){
    case 6:case -18: break;
    case 2:case -14: ++lo;++hi;break;
    case -2:case -10: ++lo;hi+=2;break;
    case -6: hi+=2;break;
   }
   if(lo>m)return false;
  }
  return hi>=m;
 };
 auto zrec=[&](auto&& self,int at,int k)->bool{
  if(!k)return leaf();
  for(int i=at;i+k<=int(Z.size());i++){
   if(reserved[Z[i]])continue;
   mod.push_back({Z[i],2});
   bool ok=self(self,i+1,k-1);
   mod.pop_back();
   if(ok)return true;
  }
  return false;
 };
 auto prec=[&](auto&& self,int at,int k,int f)->bool{
  if(!k)return zrec(zrec,0,f);
  for(int i=at;i+k<=int(P.size());i++){
   mod.push_back({P[i],2});
   bool ok=self(self,i+1,k-1,f);
   mod.pop_back();
   if(ok)return true;
  }
  return false;
 };
 int ko=10-p-k;
 auto special=[&](auto&& self,int at,int pairs,int blanks,int loss,int freeCorr)->bool{
  if(!pairs&&!blanks){
   for(int nr=0;nr<=min(loss,freeCorr);nr++)if(prec(prec,0,nr,loss-nr))return true;
   return false;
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
 for(int j=0;j<=min(ko,p-smallpaired);j++)for(int r=0;r<=p-smallpaired-j;r++){
  int remaining=upper-(2*weight/3-52+2*k+4*p)-r;
  if(remaining>=0&&!(remaining&1)&&special(special,0,j,r,remaining/2,ko-j))return true;
 }
 return false;
}
void result(U in){
 ++scalar;
 Row q{};
 vector<int>X;
 X=positive;
 Row f{};for(int x:positive)f[x]=chi(x,peak);
 for(;in;in&=in-1){int x=N[tz(in)];X.push_back(x);f[x]=-chi(x,peak);}
 for(int y=0;y<128;y++){
  int T=0;for(int x:X)T+=f[x]*chi(x,y);
  int z=2*A[y]-6*T;
  assert(pal(z)||pal(-z));
  q[y]=!pal(z);
 }
 if(rankq(q)!=6)return;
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
 ++hist[up+64];
 vector<int> C;for(int x:X)if(a[x])C.push_back(x);
 for(int p=smallpaired;p<=0;p++)
  if(up>=2*weight/3-52+2*k+4*p){
    ++pBudget[p];
    pMeans[p]+=meanScreen(sigma,q,C,up,p,smallpaired);
  }

}
void search(U in,U avail){
 ++nodes;
 for(;;){
  int need=quota-pc(in),left=pc(avail);
  if(need<0||need>left||pc(in&Z)>npa||pc((avail|in)&Z)<npa)return;
  if(!need||need==left){
   if(need)in|=avail;
   if(pc(in&Z)!=npa)return;
   for(const auto& c:cut)if(!(c.mask>>pc(c.p&in)&1))return;
   result(in);return;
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
void configure(U avail,int posPaired){
 for(npa=0;npa<=0-posPaired;npa++){
  cut.clear();
  for(int y=0;y<128;y++){
   U mask=0;for(unsigned i=0;i<N.size();i++)if(chi(N[i],y)<0)mask|=U(1)<<i;
   int v=0;for(int x:positive)v+=chi(x,y);
   int ok=0;
   for(int n=0;n<=quota;n++){
    int T=-quota+2*n+v,z=2*A[y^peak]-6*T;
    if(pal(z)||pal(-z))ok|=1<<n;
   }
   if(mask||!(ok&1))cut.push_back({mask,ok});
  }
  search(0,avail);
 }
}
void choosePos(int at,int left,U avail,int paired){
 if(!left){
  assert(positive.size()<=2);
  auto key=[&](bool rev){
   array<int,16> z{};
   for(int b=0;b<7;b++){
    int block=(b<e?2:0)+(peak>>b&1),c=0;
    for(unsigned i=0;i<positive.size();i++)c|=((positive[i]>>b)&1)<<(rev?positive.size()-1-i:i);
    ++z[4*block+c];
   }
   return z;
  };
  if(!positiveOrbits.insert(min(key(false),key(true))).second)return;
  configure(avail,paired);return;
 }
 for(int i=at;i+left<=int(availablePos.size());i++){
  int x=availablePos[i];
  if(paired+int(!a[x])>0)continue;
  auto it=find(N.begin(),N.end(),x);
  U updated=it==N.end()?avail:(avail&~(U(1)<<(it-N.begin())));
  positive.push_back(x);
  choosePos(i+1,left-1,updated,paired+int(!a[x]));
  positive.pop_back();
 }
}
int main(int argc,char**argv){
 assert(argc==4);k=atoi(argv[1]);e=atoi(argv[2]);int si=atoi(argv[3]);assert(k>=6&&k<=10&&e>=2&&e<=7&&(si==1||si==-1));
 Row v{};v[0]=1;for(int i=0;i<7;i++)v[1<<i]=1;v[(1<<e)-1]=si;
 H(v);
 for(int i=0;i<128;i++)a[i]=(-v[i]+130)%3-1;
 A=a;H(A);
 if(*max_element(A.begin(),A.end())> -*min_element(A.begin(),A.end())){
  for(int& u:a)u=-u;
  for(int& u:A)u=-u;
 }
 peak=min_element(A.begin(),A.end())-A.begin();
 vector<int>zeros;
 for(int x=0;x<128;x++)if(a[x]){
  ++weight;
  if(a[x]*chi(x,peak)==-1)N.push_back(x);else availablePos.push_back(x);
 }else zeros.push_back(x);
 int n=N.size();
 N.insert(N.end(),zeros.begin(),zeros.end());availablePos.insert(availablePos.end(),zeros.begin(),zeros.end());
 assert(N.size()<128&&weight%3==0);
 Z=((U(1)<<N.size())-1)^((U(1)<<n)-1);
 for(int p=0;p<=k;p++){
  int x=2*A[peak]-6*(2*p-k);
  if(!pal(x)&&!pal(-x))continue;
  quota=k-p;positiveOrbits.clear();
  choosePos(0,p,(U(1)<<N.size())-1,0);
 }
 printf("k=%d e=%d sign=%d weight=%d nodes=%lld scalar=%lld rank=%lld pins=%lld\n",k,e,si,weight,nodes,scalar,rank6,pin);
 for(int p=0;p<3;p++)printf("p=%d budget=%lld means=%lld\n",p,pBudget[p],pMeans[p]);
 for(int x=0;x<129;x++)if(hist[x])printf("upper=%d count=%lld\n",x-64,hist[x]);
}
