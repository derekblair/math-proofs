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
long long survivors[128][3]{},countw[128]{};
array<int,128> rev;
bool b(int z){return z==12||z==-4||z==-20||z==-36;}
bool allow(int A,int t){return b(2*A-6*t)||b(-(2*A-6*t));}
// Given the exact signed corrections, the palette fixes the phase
// uniquely whenever it is valid. Check its full quadratic polar rank,
// then the independent necessary sign condition on the correction sites.
bool check(const array<int,128>&A,int k,int x,int f,int y,int g){
 array<int,128> phase{};
 for(int u=0;u<128;u++){
  int T=f*(1-2*(std::popcount(unsigned(u&x))&1))+g*(1-2*(std::popcount(unsigned(u&y))&1));
  int v=2*A[u]-6*T;
  if(b(v))phase[u]=0;
  else if(b(-v))phase[u]=1;
  else return false;
 }
 auto poly=phase;
 for(int d=1;d<128;d*=2)for(int j=0;j<128;j++)if(j&d)poly[j]^=poly[j^d];
 array<int,7> rows{};
 int rank=0;
 for(int j=0;j<128;j++)if(poly[j]&&std::popcount(unsigned(j))>2)return false;
 for(int j=0;j<7;j++){
  int row=0;
  for(int l=0;l<7;l++)if(j!=l&&poly[(1<<j)^(1<<l)])row|=1<<l;
  for(int l=6;l>=0;l--)if(row>>l&1){
   if(rows[l])row^=rows[l];
   else{rows[l]=row;++rank;break;}
  }
 }
 if(rank!=6)return false;
 auto pin=[&](int z,int sign,bool paired){
  int W=0;
  for(int u=0;u<128;u++)W+=1-2*(phase[u]^(std::popcount(unsigned(z&u))&1));
  return (!paired&&!W)||W==16*sign;
 };
 return (k==0||pin(x,f,false))&&(k<2||pin(y,g,false));
}
void screen(F3 a){
 ++tried;
 int w=pc(a.p|a.n);
 int maxpair = -1;
 bool allow0 = w==24||w==36||w==42||w==48||w==54||w==60||w==84;
 if(w==27||w==39||w==45||w==57||w==63||w==87)maxpair=0;
 if(w==51)maxpair=1;
 if(!allow0&&maxpair<0)return;
 ++eligible;++countw[w];
 int t=0;
 for(int j=0;j<7;j++)if(pc((a.p|a.n)&C[1<<j].n)&1)t|=1<<j;
 int a0=pc(a.p)-pc(a.n);
 auto wt=[&](int y){return pc(a.p^C[y].n)-pc(a.n^C[y].n);};
 auto ax=[&](int x){return int(a.p>>x&1)-int(a.n>>x&1);};
 array<int,128> A{};
 if(w&1){
  int sx=ax(t);
  if(!sx&&!maxpair)return;
  if(!allow(a0,1)&&!allow(a0,-1))return;
  for(int u=0;u<128;u++)A[u]=wt(u);
  for(int f:{1,-1})if(!sx||sx==f)survivors[w][1]+=check(A,1,t,f,0,0);
  return;
 }
 // k=0 needs even parity on every character cut; k=2 needs
 // a nonzero XOR of its two distinct correction sites.
 if(!t){
  if(!allow(a0,0))return;
  for(int u=0;u<128;u++){A[u]=wt(u);if(!allow(A[u],0))return;}
  survivors[w][0]+=check(A,0,0,0,0,0);return;
 }
 if(w!=54)return; // full-rank k=9, with no paired sites
 const int p=0;
 if(!allow(a0,0)&&!allow(a0,2)&&!allow(a0,-2))return;
 for(int u=0;u<128;u++){A[u]=wt(u);if(!allow(A[u],0)&&!allow(A[u],2)&&!allow(A[u],-2))return;}
 for(int x=0;x<128;x++){
  int y=x^t;if(x>=y)continue;
  int sx=ax(x),sy=ax(y);
  for(int f:{1,-1})for(int g:{1,-1})
   if((!sx||sx==f)&&(!sy||sy==g)&&int(!sx)+int(!sy)<=p)
     survivors[w][2]+=check(A,2,x,f,y,g);
 }
}
void sig(int j,F3 a){
 if(j==Ecnt){screen(a);return;}
 sig(j+1,a+C[E[j]]);
 sig(j+1,a+neg(C[E[j]]));
}
F3 base;
uint64_t lexWord(array<int,15> S){
 array<int,7> ext{};
 int n=0;
 for(int x:S)if(std::popcount(unsigned(x))>=2)ext[n++]=rev[x];
 assert(n==7);
 std::sort(ext.rbegin(),ext.rend());
 uint64_t z=0;
 for(int i=6;i>=0;i--)for(auto it=ext.rbegin();it!=ext.rend();++it)z=(z<<1)|(*it>>i&1);
 return z;
}
bool minimized(){
 array<int,15>S{};
 for(int i=0;i<7;i++){S[i+1]=1<<i;S[8+i]=E[i];}
 const uint64_t w=lexWord(S);
 uint64_t stored=0;
 for(int i=0;i<7;i++)for(int j=6;j>=0;j--)stored=(stored<<1)|(E[j]>>i&1);
 assert(w==stored); // comparator uses the exact order traversed by run()
 for(int x:E){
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
int main(){
 Ecnt=7;
 for(int x=0;x<128;x++)for(int i=0;i<7;i++)rev[x]=(rev[x]<<1)|(x>>i&1);
 for(int y=0;y<128;y++)for(int x=0;x<128;x++)(std::popcount(unsigned(x&y))&1?C[y].n:C[y].p)|=U(1)<<x;
 base=C[0];for(int j=0;j<7;j++)base=base+C[1<<j];
 run(0,0, (1<<Ecnt)-2);
 printf("size 15 shapes %lld rows %lld eligible %lld\n",shapes,tried,eligible);
 for(int w=0;w<128;w++)if(countw[w])printf("w=%d rows=%lld zero=%lld one=%lld two=%lld\n",w,countw[w],survivors[w][0],survivors[w][1],survivors[w][2]);
}
