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
using B=uint64_t;
using S=uint16_t;
array<array<int,16>,65536> f;
array<int,3> co;
vector<S> all5,basis5;
array<array<vector<B>,11>,16> masks;
long long tested,ranked,pinned,correlated,meansCount;
void record(S x,S y,S z){
 ++tested;
 vector<int>C;
 Row row{};
 row[0]=1;
 array<S,3> Sg={x,y,z};
 for(int i=0;i<3;i++)for(unsigned b=Sg[i];b;b&=b-1){
  int q=co[i]+8*countr_zero(b);
  row[q]=a[q];C.push_back(q);
 }
 H(row);
 Row q{};
 for(int y=0;y<128;y++){
  int t=2*A[y]-6*row[y];
  assert(pal(t)||pal(-t));
  q[y]=!pal(t);
 }
 if(rankq(q)!=6)return;
 ++ranked;
 for(int& t:q)t=1-2*t;const Row sigma=q;H(q);
 if(q[0]!=16)return;
 for(int x:C)if(q[x]&&q[x]!=16*a[x])return;
 ++pinned;
 int up=0;for(int x=0;x<128;x++)if(!a[x]&&!q[x])++up;
 for(int x:C)if(!q[x])--up;
 int need=72-2*(m+128+w-weight+3*(w-quota))/3+4;
 if(up<need)return;
 ++correlated;
 if(oppositeMeans(sigma,q,C,1,up))++meansCount;
}
int main(int argc,char**argv){
 assert(argc==3);int b=atoi(argv[1]),c=atoi(argv[2]);
 Row v{};v[0]=v[1]=v[2]=v[4]=v[b]=v[c]=1;H(v);
 w=17;m=17;weight=48;quota=16;paired=1;
 int h=0;
 for(int x=0;x<128;x++){a[x]=(-v[x]+130)%3-1;if(x<8&&a[x])co[h++]=x;}
 assert(h==3&&a[0]==0);
 A=a;H(A);
 for(unsigned x=0;x<65536;x++)if(popcount(x)==5){
  all5.push_back(x);
  for(int y=0;y<16;y++)for(unsigned z=x;z;z&=z-1)f[x][y]+=chi(countr_zero(z),y);
 }
 const size_t n=(all5.size()+63)/64;
 for(int i=0;i<16;i++)for(auto& t:masks[i])t.assign(n,0);
 for(size_t i=0;i<all5.size();i++)for(int s=1;s<16;s++)masks[s][f[all5[i]][s]+5][i/64]|=B(1)<<(i%64);
 for(S u:{S(31),S(1+2+4+16+256)})for(S v:all5)if(v&1){
  vector<B> live(n,~B(0));bool ok=true;
  for(int s=1;s<16;s++){
   int va=a[co[0]]*f[u][s],vb=a[co[1]]*f[v][s];
   bool accept[11]={};
   for(int vc=-5;vc<=5;vc+=2){
    accept[vc+5]=true;
    for(int y=0;y<8;y++){
     int t=1+va*chi(co[0],y)+vb*chi(co[1],y)+a[co[2]]*vc*chi(co[2],y);
     if(abs(t)!=2&&abs(t)!=6){accept[vc+5]=false;break;}
    }
   }
   bool any=false;
   for(size_t i=0;i<n;i++){
    B keep=0;for(int q=0;q<=10;q+=2)if(accept[q])keep|=masks[s][q][i];
    live[i]&=keep;any|=bool(live[i]);
   }
   if(!any){ok=false;break;}
  }
  if(ok)for(size_t i=0;i<n;i++)for(B z=live[i];z;z&=z-1)record(u,v,all5[64*i+countr_zero(z)]);
 }
 printf("extras=%d,%d scalar=%lld rank=%lld pins=%lld budget=%lld means=%lld\n",b,c,tested,ranked,pinned,correlated,meansCount);
}
