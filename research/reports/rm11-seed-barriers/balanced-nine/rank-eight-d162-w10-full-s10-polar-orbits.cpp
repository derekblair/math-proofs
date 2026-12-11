#include <cstdint>
#include <array>
#include <bit>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cassert>
#include <climits>
#include <cstdlib>
using namespace std;
using U=__uint128_t;
using Row=array<int,128>;
int chi(int x,int y){return 1-2*(popcount(unsigned(x&y))&1);}
int pc(U x){return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
int tz(U x){assert(x);return uint64_t(x)?countr_zero(uint64_t(x)):64+countr_zero(uint64_t(x>>64));}
void H(Row& a){for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){int b=a[x],c=a[x|d];a[x]=b+c;a[x|d]=b-c;}}
bool pal(int v){return v==12||v==-4||v==-20||v==-36;}
array<U,128> scalarNeg;
array<U,7> mobiusMask{};
U degree2=0;
array<int,128> position;
int xrSupport;
int rankq(U p){
 for(int i=0;i<7;i++)p^=(p<<(1<<i))&mobiusMask[i];
 if(p&~degree2)return -1;
 int r=0,R[7]={};
 for(int i=0;i<7;i++){
  int x=0;for(int j=0;j<7;j++)if(j!=i)x|=int((p>>((1<<i)^(1<<j)))&1)<<j;
  for(int j=6;j>=0;j--)if(x>>j&1){if(R[j])x^=R[j];else{R[j]=x;r++;break;}}
 }
 return r;
}
array<uint64_t,128> outer{};
uint64_t basePolar;
array<U,128> coordNeg;
array<int,128> zeroNeg;
int radical6(uint64_t mat){
 int base[7]{},r=0;
 for(int i=0;i<7;i++){
  int x=(mat>>(7*i))&127;
  for(int j=6;j>=0;j--)if(x>>j&1){
   if(base[j])x^=base[j];else{base[j]=x;r++;break;}
  }
 }
 if(r!=6)return 0;
 int u=0;
 for(int j=0;j<7;j++)if(!base[j]||chi(base[j],u)<0)u|=1<<j;
 return u;
}
Row a,A;
vector<Row> autos;
long long representatives;
int x1,x2,s1,s2,quota,weight;
vector<int>N;
struct Cut{U p;int mask;};
vector<Cut> cut;
long long nodes,scalar,rank6,pin,budget,means;
array<long long,129> hist;
const int paired=0;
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
 const int threshold=72-2*(185-weight-3*quota)/3;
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
           if(lo>17)return false;
         }
         return hi>=17;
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
 const int kOpp=10-p-quota;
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
void result(U in){
 ++scalar;
 uint64_t mat=basePolar;
 for(U b=in;b;b&=b-1)mat^=outer[N[tz(b)]];
 const int r=radical6(mat);
 if(!r)return;
 ++rank6;
 auto scalarSign=[&](int y){
  int z=2*A[y]-6*(quota-2*pc(in&scalarNeg[y]));
  assert(pal(z)||pal(-z));
  return !pal(z);
 };
 const bool offset=scalarSign(0)^scalarSign(r);
 const int nz=zeroNeg[r],nx=pc(in&coordNeg[r]);
 const int up=offset?(128-weight-nz-quota+nx):(nz-nx);
 int arg=17+138-weight+3*(10-quota);
 assert(arg%3==0);
 int need=72-2*arg/3;
 if(up<need)return;
 U signs=0;
 for(int y=0;y<128;y++)signs|=U(scalarSign(y))<<y;
 assert(rankq(signs)==6);
 Row q{};
 for(int y=0;y<128;y++)q[y]=1-2*int((signs>>y)&1);
 vector<int>X;
 for(U b=in;b;b&=b-1)X.push_back(N[tz(b)]);
 const Row sigma=q;
 H(q);
 int compare=0;
 for(int x=0;x<128;x++){
  assert(bool(q[x])==(bool(chi(x,r)<0)==offset));
  if(a[x]==0&&!q[x])++compare;
 }
 for(int x:X){
  if(q[x]&&q[x]!=16*a[x])return;
  if(!q[x])--compare;
 }
 assert(compare==up);
 ++pin;
 ++budget;
 U original=0;
 for(int x:X)original|=U(1)<<x;
 for(const auto& a:autos){
   U image=0;
   for(int x:X)image|=U(1)<<a[x];
   U diff=image^original;
   if(diff&&(image&(diff&-diff)))return;
 }
 ++representatives;
 means+=oppositeMeans(sigma,q,X,0,up);

}
void search(U in,U avail){
 ++nodes;
 for(;;){
  int need=quota-pc(in),left=pc(avail);
  if(need<0||need>left)return;
  if(!need||need==left){
   if(need)in|=avail;
   for(const auto& c:cut)if(!(c.mask>>pc(c.p&in)&1))return;
   result(in);return;
  }
  if(need<=2){
   int xr=xrSupport;
   for(U b=in;b;b&=b-1)xr^=N[tz(b)];
   auto exact=[&](U got){
    for(const auto& c:cut)if(!(c.mask>>pc(c.p&got)&1))return;
    result(got);
   };
   if(need==1){
    int j=position[xr];if(j>=0&&(avail>>j&1))exact(in|(U(1)<<j));
   }else for(U b=avail;b;b&=b-1){
    int i=tz(b),j=position[N[i]^xr];
    if(j>i&&(avail>>j&1))exact(in|(U(1)<<i)|(U(1)<<j));
   }
   return;
  }
  U forceIn=0,forceOut=0, best=avail;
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
void anchor(U in,U avail,const vector<int>& stabilizer,int depth){
 if(!depth||stabilizer.size()<4){search(in,avail);return;}
 int leftNeeded=quota-pc(in);
 if(leftNeeded<depth){search(in,avail);return;}
 U tail=avail;
 for(U a=avail;a;a&=a-1){
  int i=tz(a),x=N[i];
  tail&=~(U(1)<<i);
  if(pc(tail)<leftNeeded-1)break;
  bool minimum=true;
  for(int g:stabilizer)if(autos[g][x]<x){minimum=false;break;}
  if(!minimum)continue;
  vector<int> next;
  for(int g:stabilizer)if(autos[g][x]==x)next.push_back(g);
  anchor(in|(U(1)<<i),tail,next,depth-1);
 }
}
int main(int argc,char**argv){
 assert(argc==2||argc==3);
 FILE* f=fopen(argv[1],"r");assert(f);
 Row p{};
 while(fscanf(f,"%d",&p[0])==1){
  for(int j=1;j<128;j++)assert(fscanf(f,"%d",&p[j])==1);
  autos.push_back(p);
 }
 fclose(f);
 assert(!autos.empty());
 for(int y=0;y<128;y++){
   for(int i=0;i<7;i++)if(y>>i&1)outer[y]|=uint64_t(y)<<(7*i);
   if(popcount(unsigned(y))<=2)degree2|=U(1)<<y;
   for(int j=0;j<7;j++)if(y>>j&1)mobiusMask[j]|=U(1)<<y;
 }
 while(scanf("%d%d%d%d%d",&x1,&x2,&s1,&s2,&quota)==5){
  Row v{};v[0]=1;for(int i=0;i<7;i++)v[1<<i]=1;v[x1]=s1;v[x2]=s2;
  H(v);
  for(int i=0;i<128;i++)a[i]=(-v[i]+130)%3-1;
  A=a;H(A);
  weight=0;N.clear();cut.clear();
  for(int x=0;x<128;x++)if(a[x]){++weight;N.push_back(x);}
  position.fill(-1);xrSupport=0;basePolar=0;
  for(unsigned i=0;i<N.size();i++){position[N[i]]=i;xrSupport^=N[i];basePolar^=outer[N[i]];}
  nodes=scalar=rank6=pin=budget=means=representatives=0;hist.fill(0);
  for(int y=0;y<128;y++){
   U mask=0;coordNeg[y]=0;zeroNeg[y]=0;
   for(int x=0;x<128;x++)if(!a[x]&&chi(x,y)<0)++zeroNeg[y];
   for(unsigned i=0;i<N.size();i++){
    int c=chi(N[i],y);
    if(a[N[i]]*c<0)mask|=U(1)<<i;
    if(c<0)coordNeg[y]|=U(1)<<i;
   }
   int ok=0;
   for(int n=0;n<=quota;n++){
    int T=quota-2*n, z=2*A[y]-6*T;
    if(pal(z)||pal(-z))ok|=1<<n;
   }
   scalarNeg[y]=mask;
   if(mask||!(ok&1))cut.push_back({mask,ok});
  }
  vector<int> stab;
  for(int g=0;g<int(autos.size());g++){
   for(int x:N)assert(a[autos[g][x]]);
   stab.push_back(g);
  }
  anchor(0,(U(1)<<N.size())-1,stab,argc==3?atoi(argv[2]):3);
  printf("%d %d %d %d k=%d w=%d nodes=%lld scalar=%lld rank=%lld pins=%lld budget=%lld representatives=%lld means=%lld\n",x1,x2,s1,s2,quota,weight,nodes,scalar,rank6,pin,budget,representatives,means);
  fflush(stdout);
 }
}
