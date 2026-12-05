#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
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
array<int,10>X;
int r;
long long forms,numSigns,basePin,possible,phases,pinned,printed;
bool pin(U q,int signs){
 for(int i=0;i<10;i++){
  int w=128-2*pc(q^neg[X[i]]);
  if(w&&w!=16*(i<=r?1:1-2*(signs>>(i-r-1)&1)))return false;
 }
 return true;
}
void shape(){
 ++forms;
 for(unsigned sig=0;sig<(1u<<(9-r));sig++)if(!(popcount(sig)&1)){
  ++numSigns;
  U Q=0,peak=0,ten=0;
  for(int y=0;y<128;y++){
   int n=0;
   for(int i=0;i<10;i++)n+=chi(X[i],y)^(i>r&&((sig>>(i-r-1))&1));
   assert(!(n&1));
   if(!((n>>1)&1))Q|=U(1)<<y;
   if(abs(10-2*n)>=6)peak|=U(1)<<y;
   if(abs(10-2*n)==10)ten|=U(1)<<y;
  }
  Matrix P=polar(Q);
  if(matrank(P)==6&&pin(Q,sig)){++basePin;if(printed++<20){printf("base pin sign %u X",sig);for(int x:X)printf(" %d",x);puts("");}}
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
   ++pinned;
   if(printed++<20){printf("hull pin sign %u hull %d %d %d peak %d X",sig,h.a,h.b,h.z,pc(good));for(int x:X)printf(" %d",x);puts("");}
  }
 }
}
void rec(int i,int low,int z){
 if(i==9){
  if(z<low||z>=(1<<r)||popcount(unsigned(z))<2)return;
  X[i]=z;shape();return;
 }
 for(int x=low;x<(1<<r);x++)if(popcount(unsigned(x))>=2){X[i]=x;rec(i+1,x+1,z^x);}
}
int main(){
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
  forms=numSigns=basePin=possible=phases=pinned=printed=0;
  rec(r+1,3,(1<<r)-1);
  const long long expectedForms[]={27,470,455,56},expectedSigns[]={432,3760,1820,112};
  const long long expectedHull[]={405,7495950,5907825,328104},expectedPhases[]={0,7288320,5441310,275184};
  assert(forms==expectedForms[r-4]&&numSigns==expectedSigns[r-4]&&possible==expectedHull[r-4]&&phases==expectedPhases[r-4]);
  assert(basePin==0&&pinned==0);
  printf("rank %d forms %lld signed %lld base-pin %lld hull-geometry %lld phases %lld pins %lld\n",r,forms,numSigns,basePin,possible,phases,pinned);
  fflush(stdout);
 }
}
