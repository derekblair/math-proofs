#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=__uint128_t;
using Matrix=array<int,7>;
array<U,128> neg{};
int pc(U x){return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
int tz(U x){return uint64_t(x)?countr_zero(uint64_t(x)):64+countr_zero(uint64_t(x>>64));}
int chi(int a,int b){return popcount(unsigned(a&b))&1;}
int push(Matrix& R,int x){
 for(int i=6;i>=0;i--)if(x>>i&1){if(R[i])x^=R[i];else{R[i]=x;return 1;}}
 return 0;
}
int matrank(Matrix M){
 Matrix R{};int r=0;
 for(int x:M)r+=push(R,x);
 return r;
}
int affineRank(U S){
 if(!S)return -1;
 int x=tz(S),r=0;Matrix R{};
 while(S){r+=push(R,tz(S)^x);S&=S-1;}
 return r;
}
Matrix polar(U q){
 Matrix z{};
 for(int i=0;i<7;i++)for(int j=0;j<7;j++)if(i!=j)
 z[i]|=int(((q>>((1<<i)^(1<<j)))^(q>>(1<<i))^(q>>(1<<j))^q)&1)<<j;
 return z;
}
struct Hull{U pts;Matrix P;int a,b,z;};
vector<Hull> hulls;
array<int,12>X;
int r;
int allowedPaired=0;
long long forms,numSigns,basePin,possible,phases,pinned,printed;
bool pin(U q,int signs){
 for(int i=0;i<12;i++){
  int w=128-2*pc(q^neg[X[i]]);
  if(w&&w!=16*(i<=r?1:1-2*(signs>>(i-r-1)&1)))return false;
 }
 return true;
}
array<int,128>T;
long long bchoices,bscalar,bsigns;
bool palette(int b){return b==12||b==-4||b==-20||b==-36;}
void peaksix(U M,const array<int,6>& P,int depth,Matrix R,U Q,U Hmask,int signs){
 if(depth==6){
  ++bchoices;
  array<int,32>B{},Y{};
  Y[0]=P[0];
  int f=0,base=int(Q>>P[0]&1)^(abs(T[P[0]])==10);
  for(int i=1;i<6;i++)
   f|=(int(Q>>P[i]&1)^(abs(T[P[i]])==10)^base)<<(i-1);
  for(int j=0;j<32;j++){
   if(j){int k=countr_zero(unsigned(j));Y[j]=Y[j^(1<<k)]^P[k+1]^P[0];}
   int w=popcount(unsigned(j));
   B[j]=(w<=1?9:w<=3?-3:1)*(1-2*(chi(f,j)^base));
   int val=(8*B[j]-6*T[Y[j]])*(2*int(Q>>Y[j]&1)-1);
   if(!palette(val))return;
  }
  ++bscalar;
  int zero=0;
  for(int i=0;i<12;i++){
   int a=0;for(int j=0;j<32;j++)a+=B[j]*(1-2*chi(X[i],Y[j]));
   int s=i<=r?1:1-2*(signs>>(i-r-1)&1);
   if(a!=32*s){
    if(a||++zero>allowedPaired||pc((Q^Hmask)^neg[X[i]])==64)return;
   }
  }
  ++bsigns;
  return;
 }
 while(pc(M)>=6-depth){
  int y=tz(M);M&=M-1;
  Matrix s=R;
  if(depth&&!push(s,y^P[0]))continue;
  auto n=P;n[depth]=y;
  peaksix(M,n,depth+1,s,Q,Hmask,signs);
 }
}
void shape(){
 int prev=-1;
 for(int y=r-1;y>=0;y--){
  int row=0;
  for(int j=r+1;j<12;j++)row=2*row+(X[j]>>y&1);
  if(row<prev)return;
  prev=row;
 }
 ++forms;
 for(unsigned sig=0;sig<(1u<<(11-r));sig++)if(popcount(sig)&1){
  ++numSigns;
  U Q=0,peak=0,ten=0;
  for(int y=0;y<128;y++){
   int n=0;
   for(int i=0;i<12;i++)n+=chi(X[i],y)^(i>r&&((sig>>(i-r-1))&1));
   assert(n&1);T[y]=12-2*n;
   if(!((n>>1)&1))Q|=U(1)<<y;
   if(abs(12-2*n)>=6)peak|=U(1)<<y;
   if(abs(12-2*n)==10)ten|=U(1)<<y;
  }
  Matrix P=polar(Q);
  if(matrank(P)==6&&pin(Q,sig)){++basePin;if(printed++<0){printf("base pin sign %u X",sig);for(int x:X)printf(" %d",x);puts("");}}
  if(pc(ten)>32)continue;
  for(const auto&h:hulls){
   if(ten&~h.pts)continue;
   U good=peak&h.pts;
   if(pc(good)<6||affineRank(good)<5)continue;
   ++possible;
   Matrix m=P;for(int i=0;i<7;i++)m[i]^=h.P[i];
   if(matrank(m)!=6)continue;
   ++phases;
   if(!pin(Q^h.pts,sig))continue;
   ++pinned;peaksix(good,{},0,{},Q,h.pts,sig);
   if(printed++<0){printf("hull pin sign %u hull %d %d %d peak %d X",sig,h.a,h.b,h.z,pc(good));for(int x:X)printf(" %d",x);puts("");}
  }
 }
}
void rec(int i,int low,int z){
 if(i==11){
  if(z<low||z>=(1<<r)||popcount(unsigned(z))<2)return;
  X[i]=z;shape();return;
 }
 for(int x=low;x<(1<<r);x++)if(popcount(unsigned(x))>=2){X[i]=x;rec(i+1,x+1,z^x);}
}
int main(int argc,char** argv){
 allowedPaired=argc>1?atoi(argv[1]):0;
 assert(0<=allowedPaired&&allowedPaired<=3);
 for(int x=0;x<128;x++)for(int y=0;y<128;y++)if(chi(x,y))neg[x]|=U(1)<<y;
 for(int a=1;a<128;a++)for(int b=a+1;b<128;b++)if((a^b)>b){
  for(int z=0;z<4;z++){
   U pts=(z&1?neg[a]:~neg[a])&(z&2?neg[b]:~neg[b]);
   hulls.push_back({pts,polar(pts),a,b,z});
  }
 }
 assert(hulls.size()==10668);
 for(r=4;r<=7;r++){
  X[0]=0;for(int i=0;i<r;i++)X[i+1]=1<<i;
  forms=numSigns=basePin=possible=phases=pinned=printed=bchoices=bscalar=bsigns=0;
  rec(r+1,3,(1<<r)-1);
  const long long expectedForms[]={13,740,1529,467},expectedSigns[]={832,23680,24464,3736};
  const long long expectedHull[]={54496,77846420,70283376,7565098};
  const long long expectedPhases[]={0,57719808,56996580,6310402};
  assert(forms==expectedForms[r-4]&&numSigns==expectedSigns[r-4]&&possible==expectedHull[r-4]&&phases==expectedPhases[r-4]);
  assert(basePin==0&&pinned==(r==7?21504:0)&&bchoices==pinned&&bscalar==pinned&&bsigns==0);
  printf("rank %d forms %lld signed %lld base-pin %lld hull-geometry %lld phases %lld pins %lld\n",r,forms,numSigns,basePin,possible,phases,pinned);
  printf("peak joins %lld scalar %lld signs %lld\n",bchoices,bscalar,bsigns);
  fflush(stdout);
 }
}
