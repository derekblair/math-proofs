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
#include <functional>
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
int E,w,m,quota,weight,pmax;
Row siteSign;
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
int paired;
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
 const int threshold=72-2*(m+128+w-weight+3*(w-quota))/3+4*p;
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
           if(lo>m)return false;
         }
         return hi>=m;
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
using S=uint16_t;
using F=array<int,11>;
array<int,11> cosets;
array<int,11> nk;
array<int,16> aq,Aq;
int pc16(S s){return popcount(unsigned(s));}
int pf(int y,S s){int r=0;for(unsigned b=s;b;b&=b-1)r+=chi(countr_zero(b),y);return r;}
array<array<int,8>,256> FW;
array<vector<F>,8> tuples;
int pairCoset,pairSign;
long long nodesC,scalarC,rankC,pinC,budgetC,meanC;
using Domains=array<vector<S>,11>;

void record(const Domains& D){
 ++scalarC;
 vector<int>X,C;
 Row v{};
 for(int i=0;i<11;i++){
  assert(D[i].size()==1);
  for(unsigned b=D[i][0];b;b&=b-1){
   int x=cosets[i]+16*countr_zero(b);
   C.push_back(x);X.push_back(x);
   v[x]=a[x];assert(v[x]==aq[cosets[i]]);
  }
 }
 if(paired){assert(v[pairCoset]==0&&a[pairCoset]==0);v[pairCoset]=pairSign;X.push_back(pairCoset);}
 H(v);
 Row q{};
 for(int y=0;y<128;y++){
  int z=2*A[y]-6*v[y];
  assert(pal(z)||pal(-z));q[y]=!pal(z);
 }
 if(rankq(q)!=6)return;
 ++rankC;
 for(int& y:q)y=1-2*y;
 const Row sigma=q;H(q);
 for(int x:C)if(q[x]&&q[x]!=16*a[x])return;
 if(paired&&q[pairCoset]!=16*pairSign)return;
 ++pinC;
 int up=0;
 for(int x=0;x<128;x++)if(!a[x]&&!q[x])++up;
 for(int x:C)if(!q[x])--up;
 const int need=72-2*(m+128+w-weight+3*(w-quota))/3+4*paired;
 if(up<need)return;
 ++budgetC;
 if(oppositeMeans(sigma,q,C,paired,up)){
  ++meanC;
  printf("mean candidate: ");for(int z:X)printf("%d ",z);printf("up=%d need=%d\n",up,need);fflush(stdout);
 }
}
void walk(Domains D){
 ++nodesC;
 for(;;){
  array<array<unsigned,11>,8> vals{},newvals{};
  for(int y=1;y<8;y++)for(int i=0;i<11;i++)for(S b:D[i])vals[y][i]|=1u<<(FW[b][y]+4);
  for(int y=1;y<8;y++){
   for(const F& t:tuples[y]){
    bool ok=true;
    for(int i=0;i<11;i++)if(!(vals[y][i]>>(t[i]+4)&1)){ok=false;break;}
    if(ok)for(int i=0;i<11;i++)newvals[y][i]|=1u<<(t[i]+4);
   }
   if(!newvals[y][0])return;
  }
  bool change=false;
  for(int i=0;i<11;i++){
   auto it=remove_if(D[i].begin(),D[i].end(),[&](S b){
    for(int y=1;y<8;y++)if(!(newvals[y][i]>>(FW[b][y]+4)&1))return true;
    return false;
   });
   if(it!=D[i].end()){change=true;D[i].erase(it,D[i].end());}
   if(D[i].empty())return;
  }
  if(!change)break;
 }
 int best=-1;
 for(int i=0;i<11;i++)if(D[i].size()>1&&(best<0||D[i].size()<D[best].size()))best=i;
 if(best<0){record(D);return;}
 auto vals=D[best];
 for(S b:vals){D[best]={b};walk(D);}
}
vector<array<int,8>> linear;
void lin(int j,array<int,8> L,unsigned used){
 if(j==3){linear.push_back(L);return;}
 for(int f=1;f<8;f++)if(!(used>>f&1)){
  auto M=L;unsigned z=used;
  for(int i=0;i<(1<<j);i++){M[i+(1<<j)]=L[i]^f;z|=1u<<M[i+(1<<j)];}
  lin(j+1,M,z);
 }
}
bool canonical(S mask){
 for(const auto& P:linear){
  S next=0;
  for(unsigned b=mask;b;b&=b-1)next|=S(1)<<P[countr_zero(b)];
  if(next<mask)return false;
 }
 return true;
}
bool inSpan(int x,vector<int> b){
 vector<int>s={0};
 for(int v:b){auto y=s;for(int z:y)s.push_back(z^v);}
 return find(s.begin(),s.end(),x)!=s.end();
}
void run(int caseNo){
 int cref=-1,refi=-1,first=-1;
 array<bool,11> anchor{};
 vector<int> piv;
 if(!paired){
  for(int i=0;i<11;i++)if(refi<0||nk[i]>nk[refi])refi=i;
  cref=cosets[refi];anchor[refi]=true;first=refi;
 }else cref=pairCoset;
 for(int step=0;step<4;step++){
  int best=-1;
  for(int i=0;i<11;i++)if(nk[i]&&!anchor[i]&&!inSpan(cosets[i]^cref,piv))
   if(best<0||nk[i]>nk[best])best=i;
  if(best<0){printf("case=%d projected rank too low means=0\n",caseNo);return;}
  anchor[best]=true;piv.push_back(cosets[best]^cref);
  if(first<0)first=best;
 }
 Domains D;
 for(int i=0;i<11;i++)for(unsigned b=0;b<256;b++){
   if(pc16(b)!=nk[i]||(anchor[i]&&!(b&1)))continue;
   if(i==first&&!canonical(b))continue;
   D[i].push_back(b);
 }
 for(int y=1;y<8;y++){
  tuples[y].clear();
  F L{};
  auto gen=[&](auto&& self,int j)->void{
   if(j==11){
    array<int,16> v{};
    for(int i=0;i<11;i++)v[cosets[i]]=aq[cosets[i]]*L[i];
    if(paired)v[pairCoset]=pairSign;
    for(int z=0;z<16;z++){
     int s=0;for(int i=0;i<16;i++)s+=v[i]*chi(z,i);
     if(abs(s)!=2&&abs(s)!=6)return;
    }
    tuples[y].push_back(L);return;
   }
   unsigned b=0;
   for(S x:D[j])b|=1u<<(FW[x][y]+4);
   for(;b;b&=b-1){L[j]=countr_zero(b)-4;self(self,j+1);}
  };
  gen(gen,0);
  if(tuples[y].empty()){printf("case=%d fiber table empty means=0\n",caseNo);return;}
 }
 nodesC=scalarC=rankC=pinC=budgetC=meanC=0;
 walk(D);
 printf("case=%d paired=%d nodes=%lld scalar=%lld rank=%lld pins=%lld budget=%lld means=%lld\n",caseNo,paired,nodesC,scalarC,rankC,pinC,budgetC,meanC);
 fflush(stdout);
}
int main(int argc,char**argv){
 assert(argc==2);
 const int c=atoi(argv[1]);
 w=19;m=16;quota=18;weight=88;
 int j=0;
 for(int x=0;x<16;x++){
  aq[x]=(5-2*pc16(x)+130)%3-1;
  if(aq[x])cosets[j++]=x;
 }
 assert(j==11);
 for(int x=0;x<128;x++)a[x]=aq[x&15];
 A=a;H(A);
 array<int,8> I{};lin(0,I,1);
 assert(linear.size()==168);
 for(int b=0;b<256;b++)for(int y=0;y<8;y++)FW[b][y]=pf(y,b);
 assert(scanf("%d%d%d",&paired,&pairCoset,&pairSign)==3);
 for(int i=0;i<11;i++)assert(scanf("%d",&nk[i])==1);
 assert(accumulate(nk.begin(),nk.end(),0)==18-paired);
 run(c);
}
