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
int quota,paired,ww,rd,N0,liftSize,side,opposite,pmax;
array<long long,3> budget,means;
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
 const int threshold=72-2*(opposite+160-ww-3*quota)/3+4*p;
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
           if(lo>opposite)return false;
         }
         return hi>=opposite;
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
 const int kOpp=8-p-quota;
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
void result(U pos,U neg){
 ++scalar; Row q{};
 for(int y=0;y<128;y++){
  int t=0;
  for(U b=pos;b;b&=b-1)t+=chi(tz(b),y);
  for(U b=neg;b;b&=b-1)t-=chi(tz(b),y);
  int z=2*A[y]-6*t;
  assert(pal(z)||pal(-z));q[y]=!pal(z);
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
 for(int p=paired;p<=min(pmax,8-quota);p++)if(up>=72-2*(opposite+160-ww-3*quota)/3+4*p){
   ++budget[p];means[p]+=oppositeMeans(sigma,q,C,p,up);
 }
}
void lift(int at,U pos,U neg,R& now){
 ++liftNodes;
 for(int y=N0;y<128;y++){
  int lo=now[y]+minv[at][y],d=maxv[at][y]-minv[at][y];
  if(!(unsigned(ok[y])>>lo & ((1u<<(d+1))-1)))return;
 }
 if(at==int(opt.size())){result(pos,neg);return;}
 for(const auto& v:opt[at]){
  for(int y=N0;y<128;y++)now[y]+=v.count[y];
  lift(at+1,pos|v.pos,neg|v.neg,now);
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
    int t=x+N0*j,g=(p>>j&1)?1:-1;
    (g==1?e.pos:e.neg)|=U(1)<<t;
    for(int y=N0;y<128;y++)e.count[y]+=int(g*chi(t,y)<0);
   }
   opt.back().push_back(e);
  }
 }
 sort(opt.begin(),opt.end(),[](const auto& x,const auto& y){return x.size()<y.size();});
 int size=opt.size();assert(size<18);
 for(int y=N0;y<128;y++)minv[size][y]=maxv[size][y]=0;
 for(int i=size-1;i>=0;i--)for(int y=N0;y<128;y++){
  int lo=liftSize,hi=0;
  for(const auto& v:opt[i]){lo=min(lo,v.count[y]);hi=max(hi,v.count[y]);}
  minv[i][y]=minv[i+1][y]+lo;maxv[i][y]=maxv[i+1][y]+hi;
 }
 R zero{};lift(0,0,0,zero);
}
void project(int at,int left,R& now){
 ++projectNodes;
 int u=liftSize*(int(Uloc.size())-at);
 if(left<0||left>u)return;
 for(int y=0;y<N0;y++){
  int neg=remains[at][y],lo=now[y]+max(0,left-u+neg),hi=now[y]+min(left,neg);
  if(!(unsigned(ok[y])>>lo & ((1u<<(hi-lo+1))-1)))return;
 }
 if(at==int(Uloc.size())){options();return;}
 int x=Uloc[at],g=a[x];int& mult=g==1?positiveCount[x]:negativeCount[x];
 for(int k=0;k<=liftSize&&k<=left;k++){
  mult=k;project(at+1,left-k,now);
  for(int y=0;y<N0;y++)now[y]+=int(g*chi(x,y)<0);
 }
 mult=0;for(int y=0;y<N0;y++)now[y]-=(min(liftSize,left)+1)*int(g*chi(x,y)<0);
}
void choosePairs(int from,int left,R& now){
 if(!left){project(0,quota-paired,now);return;}
 for(int i=from;i<int(Zloc.size());i++){
  int x=Zloc[i];
  for(int p=0;p<=left&&p<=2;p++)for(int n=0;n<=left-p&&n<=2-p;n++)if(p+n){
   positiveCount[x]=p;negativeCount[x]=n;
   for(int y=0;y<N0;y++)now[y]+=chi(x,y)<0?p:n;
   choosePairs(i+1,left-p-n,now);
   for(int y=0;y<N0;y++)now[y]-=chi(x,y)<0?p:n;
  }
  positiveCount[x]=negativeCount[x]=0;
 }
}
int main(int argc,char**argv){
 side=atoi(argv[1]);pmax=atoi(argv[2]);paired=atoi(argv[3]);opposite=29-side;argc-=3;argv+=3;
 rd=atoi(argv[1]);quota=atoi(argv[2]);ww=atoi(argv[3]);
 assert((rd==5||rd==6)&&(quota==6||quota==8)&&(ww+side)%3==0&&paired<=pmax&&paired+quota<=8);
 N0=1<<rd;liftSize=128/N0;
 int E=side-1-rd;assert(argc==6+2*E);
 for(int x=0;x<128;x++){
  int t=rd+1-2*popcount(unsigned(x&(N0-1)));
  for(int i=0;i<E;i++)t+=atoi(argv[4+E+i])*chi(x,atoi(argv[4+i]));
  a[x]=((rd&1?-t:t)+130)%3-1;
  if(x<N0)(a[x]?Uloc:Zloc).push_back(x);
 }
 assert(liftSize*int(Uloc.size())==ww);
 A=a;H(A);int h=(quota-2)/2;
 int c=atoi(argv[4+2*E]),vec=atoi(argv[5+2*E]);
 for(int y=0;y<128;y++)for(int n=(h%2)^int(c==2&&y<N0);n<=quota;n+=2){
  int z=2*A[y]-6*(quota-2*n);
  int val=int(y<N0)*(c^int(popcount(unsigned(y&vec))&1));
  if(c==2?(pal(z)||pal(-z)):pal((1-2*((1+h/2+n/2+val)&1))*z))ok[y]|=1<<n;
 }
 sort(Uloc.begin(),Uloc.end(),[](int x,int z){
  auto score=[](int x){int n=0;for(int y=0;y<N0;y++)if(abs(A[y])>=24&&a[x]*chi(x,y)<0)++n;return n;};
  return score(x)!=score(z)?score(x)>score(z):x<z;
 });
 remains.resize(Uloc.size()+1);
 for(int i=int(Uloc.size())-1;i>=0;i--){
  remains[i]=remains[i+1];
  for(int y=0;y<N0;y++)remains[i][y]+=liftSize*int(a[Uloc[i]]*chi(Uloc[i],y)<0);
 }
 R zero{};choosePairs(0,paired,zero);
 printf("projectNodes=%lld projected=%lld liftNodes=%lld scalar=%lld rank=%lld pins=%lld budget=%lld means=%lld\n",
     projectNodes,projectedCount,liftNodes,scalar,rank6,pins,budget[0]+budget[1],means[0]+means[1]);
}
