#include <functional>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using U=__uint128_t;
using std::array;
struct F3 { U p,n; };
F3 operator+(F3 a,F3 b){
 U z=~(a.p|a.n),w=~(b.p|b.n);
 return {(a.p&w)|(b.p&z)|(a.n&b.n),(a.n&w)|(b.n&z)|(a.p&b.p)};
}
F3 neg(F3 a){return {a.n,a.p};}
int pc(U a){return std::popcount(uint64_t(a))+std::popcount(uint64_t(a>>64));}
array<F3,128> C;
array<int,7>E;
int Ecnt;
long long shapes,tried,eligible;
array<int,128> rev;
int Kmax,negcode;
array<long long,8> totals{};
bool b(int z){return z==12||z==-4||z==-20||z==-36;}
bool allow(int A,int t){return b(2*A-6*t)||b(-(2*A-6*t));}
void screen(F3 signedRow){
 ++tried;
 F3 a=neg(signedRow);
 int w=pc(a.p|a.n);
 int live=0;
 if(w==42)live|=1;                 // k10, small 88, p=4
 if(w==45||w==27)live|=2;          // k10, small 88, p=3; k12, small112, p=1
 if(w==66||w==48||w==30||w==24)live|=4;
 if(w==27)live|=8;                 // k10, small112, p=1
 if(w==30)live|=16;                // k10, small112, p=0
 if(!live)return;
 int xr=0;
 for(int j=0;j<7;j++)if(pc((a.p|a.n)&C[1<<j].n)&1)xr|=1<<j;
 for(int k=w&1;k<=Kmax;k+=2){
  if(!(live>>k&1))continue;
  int seeds=3;
  for(int y=0;y<128&&seeds;y++){
   int A=pc(a.p^C[y].n)-pc(a.n^C[y].n);
   int parity=std::popcount(unsigned(xr&y))&1,present=0;
   for(int n=0;n<=k;n++)if(allow(A,k-2*n))present|=1<<((n&1)^parity);
   seeds&=present;
  }
  if(!seeds)continue;
  ++eligible;++totals[k];
  for(int i=0;i<Ecnt;i++)printf("%d ",E[i]);
  for(int i=0;i<Ecnt;i++)printf("%d ",1-2*(negcode>>i&1));
  printf("%d\n",k);
 }
}
void sig(int j,F3 a){
 if(j==Ecnt){screen(a);return;}
 sig(j+1,a+C[E[j]]);
 negcode^=1<<j;sig(j+1,a+neg(C[E[j]]));negcode^=1<<j;
}
F3 base;
uint64_t lexWord(array<int,15> S){
 array<int,7> ext{};
 int n=0;
 for(int i=0;i<8+Ecnt;i++)if(std::popcount(unsigned(S[i]))>=2)ext[n++]=rev[S[i]];
 assert(n==Ecnt);
 std::sort(ext.rbegin(),ext.rend());
 uint64_t z=0;
 for(int i=6;i>=0;i--)for(int j=Ecnt-1;j>=0;j--)z=(z<<1)|(ext[j]>>i&1);
 return z;
}
bool minimized(){
 array<int,15>S{};
 for(int i=0;i<7;i++)S[i+1]=1<<i;
 for(int i=0;i<Ecnt;i++)S[8+i]=E[i];
 const uint64_t w=lexWord(S);
 uint64_t stored=0;
 for(int i=0;i<7;i++)for(int j=Ecnt-1;j>=0;j--)stored=(stored<<1)|(E[j]>>i&1);
 assert(w==stored); // comparator uses the exact order traversed by run()
 for(int i0=0;i0<Ecnt;i0++){
  int x=E[i0];
  for(int i=0;i<7;i++)if(x>>i&1){
   auto V=S;for(int&y:V)if(y>>i&1)y^=x^(1<<i);
   if(lexWord(V)<w)return false;
  }
  if(!(std::popcount(unsigned(x))&1)){
   auto V=S;for(int&y:V)if(!(std::popcount(unsigned(y))&1))y^=x;
   if(lexWord(V)<w)return false;
  }
 }
 for(int i=0;i<7;i++){
  auto V=S;for(int&y:V)if(!(std::popcount(unsigned(y&~(1<<i)))&1))y^=1<<i;
  if(lexWord(V)<w)return false;
 }
 return true;
}
void run(int depth,int lo,int same){
 if(depth==7){
  for(int j=0;j<Ecnt;j++)if(std::popcount(unsigned(E[j]))<2)return;
  if(same)return; // equal columns are not distinct spectral points
  if(!minimized())return;
  ++shapes;sig(0,base);if(!(shapes%100000))fprintf(stderr,"shapes %lld eligible %lld\n",shapes,eligible);return;
 }
 for(int row=lo;row<(1<<Ecnt);row++){
  if(((row^ (row<<1))&row&same)!=0)continue;
  int newSame=same&~(row^(row<<1));
  for(int j=0;j<Ecnt;j++)if(row>>j&1)E[j]|=1<<depth;
  run(depth+1,row,newSame);
  for(int j=0;j<Ecnt;j++)E[j]&=~(1<<depth);
 }
}
int main(int argc,char**argv){
 assert(argc==3);Ecnt=atoi(argv[1]);Kmax=atoi(argv[2]);
 assert(Ecnt>=2&&Ecnt<=7&&Kmax>=0&&Kmax<=7);
 for(int x=0;x<128;x++)for(int i=0;i<7;i++)rev[x]=(rev[x]<<1)|(x>>i&1);
 for(int y=0;y<128;y++)for(int x=0;x<128;x++)(std::popcount(unsigned(x&y))&1?C[y].n:C[y].p)|=U(1)<<x;
 base=C[0];for(int j=0;j<7;j++)base=base+C[1<<j];
 run(0,0, (1<<Ecnt)-2);
 fprintf(stderr,"size %d shapes %lld signed rows %lld eligible %lld\n",8+Ecnt,shapes,tried,eligible);
 for(int k=0;k<=Kmax;k++)fprintf(stderr,"k=%d rows=%lld\n",k,totals[k]);
}
