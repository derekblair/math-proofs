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
array<int,6>E;
int Ecnt;
long long shapes, tried, eligible, p0,p1, exact0, exact1;
bool b(int z){return z==12||z==-4||z==-20||z==-36;}
bool allow(int A,int t){return b(2*A-6*t)||b(-(2*A-6*t));}
int rankq(array<int,128> q){
 for(int j=1;j<128;j*=2)for(int y=0;y<128;y++)if(y&j)q[y]^=q[y^j];
 for(unsigned x=0;x<128;x++)if(q[x]&&std::popcount(x)>2)return -1;
 array<int,7>R{};
 int r=0;
 for(int i=0;i<7;i++){
  int x=0;for(int j=0;j<7;j++)if(i!=j)x|=q[(1<<i)^(1<<j)]<<j;
  for(int k=6;k>=0;k--)if(x>>k&1){if(R[k])x^=R[k];else{R[k]=x;r++;break;}}
 }
 return r;
}
bool add(array<int,8>& R,int y,int b){
 for(int k=7;k>=0;k--)if(y>>k&1){
  if(R[k]){y^=R[k]&255;b^=R[k]>>8;}
  else{R[k]=y|(b<<8);return true;}
 }
 return !b;
}
void screen(F3 a){
 ++tried;
 // Sampling A at 0 immediately fixes which correction parity is possible.
 int w=pc(a.p|a.n);
 if(Ecnt==5?(w!=56&&w!=59):(w!=52&&w!=55))return;
 ++eligible;
 bool one=w&1;
 int a0=pc(a.p)-pc(a.n);
 if(one?(!allow(a0,1)&&!allow(a0,-1)):!allow(a0,0))return;
 array<int,128>A{},Q{};
 array<int,8> eq{};
 for(int y=0;y<128;y++){
  int t=pc(a.p^C[y].n)-pc(a.n^C[y].n);
  // Correct: difference of XOR popcounts yields sum a(x)*(-1)^(xy).
  A[y]=t;
  if(one){
   bool p=allow(t,1),n=allow(t,-1);
   if(!p&&!n)return;
   if(p!=n&&!add(eq,128|y,n))return;
  }else{
   if(!allow(t,0))return;
   Q[y]=!b(2*t);
  }
 }
 if(!one){++p0;if(rankq(Q)==6)++exact0;return;}
 ++p1;
 for(int z=0;z<256;z++){
  bool good=true;
  for(int v:eq)if((std::popcount(unsigned((v&255)&z))&1)!=(v>>8)){good=false;break;}
  if(!good)continue;
  for(int y=0;y<128;y++){
   int t=1-2*(std::popcount(unsigned((128|y)&z))&1),v=2*A[y]-6*t;
   Q[y]=!b(v);
  }
  exact1+=rankq(Q)==6;
 }
}
void sig(int j,F3 a){
 if(j==Ecnt){screen(a);return;}
 sig(j+1,a+C[E[j]]);
 sig(j+1,a+neg(C[E[j]]));
}
F3 base;
void run(int depth,int lo,int same){
 if(depth==7){
  for(int j=0;j<Ecnt;j++)if(std::popcount(unsigned(E[j]))<2)return;
  if(same)return; // equal columns are not distinct spectral points
  ++shapes;sig(0,base);return;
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
 Ecnt=argc>1?atoi(argv[1]):6;assert(Ecnt==5||Ecnt==6);
 for(int y=0;y<128;y++)for(int x=0;x<128;x++)(std::popcount(unsigned(x&y))&1?C[y].n:C[y].p)|=U(1)<<x;
 base=C[0];for(int j=0;j<7;j++)base=base+C[1<<j];
 run(0,0, (1<<Ecnt)-2);
 assert(shapes==(Ecnt==5?725708:18294757));
 assert(tried==(Ecnt==5?23222656:1170864448));
 assert(eligible>0&&p0==0&&p1==0&&exact0==0&&exact1==0);
 printf("eligible spatial weights %lld\n",eligible);
 printf("size %d shapes %lld rows %lld phase0 %lld quad0 %lld phase1 %lld quad1 %lld\n",Ecnt+8,shapes,tried,p0,exact0,p1,exact1);
}
