#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <cassert>
using namespace std;
using U=uint64_t;
int r,L,e,k;
U mask;
struct F3 { U p,n; };
F3 operator+(F3 a,F3 b){
 U z=~(a.p|a.n),w=~(b.p|b.n);
 return {(a.p&w)|(b.p&z)|(a.n&b.n),(a.n&w)|(b.n&z)|(a.p&b.p)};
}
F3 operator-(F3 a){return {a.n,a.p};}
F3 H[64],base;
array<int,6>E,sg;
int rev[64];
unsigned long long supports,signedRows,eligible;
bool pal(int z){return z==12||z==-4||z==-20||z==-36;}
int A(F3 a,int y){U z=H[y].n;return (128/L)*(popcount(a.p^z)-popcount(a.n^z));}
unsigned long long key(const array<int,12>& S){
 array<int,6> ext{};
 int j=0;
 for(int i=0;i<r+1+e;i++)if(popcount(unsigned(S[i]))>=2)ext[j++]=rev[S[i]];
 assert(j==e);
 sort(ext.begin(),ext.begin()+e,greater<int>());
 unsigned long long z=0;
 for(int i=r-1;i>=0;i--)for(int j=e-1;j>=0;j--)z=(z<<1)|(ext[j]>>i&1);
 return z;
}
bool minimal(){
 array<int,12> S{};
 for(int i=0;i<r;i++)S[i+1]=1<<i;
 for(int j=0;j<e;j++)S[r+1+j]=E[j];
 const auto w=key(S);
 for(int j=0;j<e;j++){
  const int x=E[j];
  for(int i=0;i<r;i++)if(x>>i&1){
   auto V=S;for(int&y:V)if(y>>i&1)y^=x^(1<<i);
   if(key(V)<w)return false;
  }
  if(!(popcount(unsigned(x))&1)){
   auto V=S;for(int&y:V)if(!(popcount(unsigned(y))&1))y^=x;
   if(key(V)<w)return false;
  }
 }
 for(int i=0;i<r;i++){
  auto V=S;for(int&y:V)if(!(popcount(unsigned(y&~(1<<i)))&1))y^=1<<i;
  if(key(V)<w)return false;
 }
 return true;
}
void output(F3 a,int b,int v){
 ++eligible;
 printf("%d %d %d ",r,k,(128/L)*popcount(a.p|a.n));
 for(int i=0;i<e;i++)printf("%d ",E[i]);
 for(int i=0;i<e;i++)printf("%d ",sg[i]);
 printf("%d %d\n",b,v);
}
void screen(F3 a){
 ++signedRows;
 if(r&1)a=-a;
 bool half=r==6&&(A(a,0)&3)==2;
 if(r==6&&!half&&(A(a,0)&3))return;
 U only0=0,only1=0;
 for(int y=0;y<L;y++){
  int t=A(a,y),b=0;
  if(half){
    for(int n=(k/2)&1;n<=k;n+=2){int z=2*t-6*(k-2*n);if(pal(z)||pal(-z))b=1;}
  }else{
    int h=(k-2)/2;
    for(int n=h&1;n<=k;n+=2){
      int z=2*t-6*(k-2*n); if((1+h/2+n/2)&1)z=-z;
      if(pal(z))b|=1;if(pal(-z))b|=2;
    }
    if(r==5&&!(b&2))return;
  }
  if(!b)return;
  if(b==1)only0|=U(1)<<y;
  if(b==2)only1|=U(1)<<y;
 }
 if(half){output(a,2,0);return;}
 if(r==5){output(a,1,0);return;}
 for(int b=0;b<2;b++)for(int v=0;v<L;v++){
   U f=b?H[v].p:H[v].n;
   if(!(f&only0)&&!(~f&only1))output(a,b,v);
 }
}
void signs(int j,F3 a){
 if(j==e){screen(a);return;}
 sg[j]=1;signs(j+1,a+H[E[j]]);
 sg[j]=-1;signs(j+1,a+-H[E[j]]);
}
void run(int depth,int lo,int same){
 if(depth==r){
  for(int j=0;j<e;j++)if(popcount(unsigned(E[j]))<2)return;
  if(same||!minimal())return;
  ++supports;signs(0,base);return;
 }
 for(int row=lo;row<(1<<e);row++){
  if(((row^(row<<1))&row&same)!=0)continue;
  int next=same&~(row^(row<<1));
  for(int j=0;j<e;j++)if(row>>j&1)E[j]|=1<<depth;
  run(depth+1,row,next);
  for(int j=0;j<e;j++)E[j]&=~(1<<depth);
 }
}
int main(int argc,char**argv){
 assert(argc==4);k=atoi(argv[3]);assert(k==6||k==8);
 r=atoi(argv[1]);int s=atoi(argv[2]);e=s-r-1;
 assert((r==5||r==6)&&10<=s&&s<=12);
 L=1<<r;
 for(int x=0;x<L;x++)for(int i=0;i<r;i++)rev[x]=(rev[x]<<1)|(x>>i&1);
 for(int x=0;x<L;x++)for(int y=0;y<L;y++)
   (popcount(unsigned(x&y))&1?H[x].n:H[x].p)|=U(1)<<y;
 base=H[0];for(int i=0;i<r;i++)base=base+H[1<<i];
 run(0,0,(1<<e)-2);
 fprintf(stderr,"r=%d s=%d supports=%llu signed=%llu eligible=%llu\n",r,s,supports,signedRows,eligible);
}
