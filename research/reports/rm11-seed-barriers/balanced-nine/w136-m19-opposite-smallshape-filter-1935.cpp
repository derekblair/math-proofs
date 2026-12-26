#include <functional>
#include <vector>
#include <tuple>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using U=__uint128_t;
using std::array;
using std::vector;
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
bool want[16][129];
array<long long,16> totals{};
struct Target{int k,w,d,use,p,id,dist;};
std::vector<Target> target[16][129];
std::vector<array<U,32>> parts[6];
std::vector<int> gs;
bool needDim[6];
int chi(int a,int b){return std::popcount(unsigned(a&b))&1;}
void geom(int d,int from,U span){
 if(gs.size()==size_t(d)){
  array<U,32>P{};
  for(int x=0;x<128;++x){
   int j=0;for(int i=0;i<d;++i)j|=chi(gs[i],x)<<i;
   P[j]|=U(1)<<x;
  }
  parts[d].push_back(P);return;
 }
 for(int x=from;x<128;++x){
  if(span>>x&1)continue;
  int ix=31-std::countl_zero(unsigned(x));
  if(!gs.empty()&&ix<=31-std::countl_zero(unsigned(gs.back())))continue;
  bool ok=true;
  for(int y:gs)if(x>>(31-std::countl_zero(unsigned(y)))&1)ok=false;
  if(!ok)continue;
  U t=span;
  for(int y=0;y<128;++y)if(span>>y&1)t|=U(1)<<(x^y);
  gs.push_back(x);geom(d,x+1,t);gs.pop_back();
 }
}
bool enough(U Z,int d,int use,int cap){
 if(!d)return true;
 if(pc(Z) > use*(128>>d)+cap)return false;
 if(d==3&&use==5){
  int low=128,n=pc(Z);
  for(int j=1;j<128;++j){int z=pc(Z&C[j].n);low=std::min(low,std::min(z,n-z));}
  if(low>cap+16)return false;
 }
 if(d==1){
  int n=pc(Z);
  // Every part indexed by a hyperplane and either side.
  for(int i=1;i<128;++i){int z=pc(Z&C[i].n);if(std::min(z,n-z)<=cap)return true;}
  return false;
 }
 int k=1<<d;
 for(const auto& P:parts[d]){
  array<int,32> h{};
  for(int i=0;i<k;++i)h[i]=pc(Z&P[i]);
  if(d==5){
   int bins[5]={};for(int i=0;i<32;i++)++bins[h[i]];
   int needed=32-use,z=0;
   for(int i=0;i<5&&needed;i++){
    int take=std::min(bins[i],needed);z+=i*take;needed-=take;
   }
   assert(!needed);
   if(z<=cap)return true;
   continue;
  }
  int z=0;
  if((d==3&&use==4)||(d==4&&use==11)){
   // The actual small-side zero cosets are an affine basis.
   array<int,32>I{};for(int i=0;i<k;++i)I[i]=i;
   std::sort(I.begin(),I.begin()+k,[&](int a,int b){return h[a]<h[b];});
   int B[5]={},n=0;
   for(int j=0;j<k&&n<d+1;++j){
    unsigned x=I[j]|k;
    while(x){
     const int v=std::countr_zero(x);
     if(!B[v]){B[v]=x;z+=h[I[j]];++n;break;}x^=B[v];
    }
   }
   assert(n==d+1);
  }else if(use==1){
   z=pc(Z)-*std::max_element(h.begin(),h.begin()+k);
  }else if(k-use==1){
   z=*std::min_element(h.begin(),h.begin()+k);
  }else if(k-use==3){
   int a=129,b=129,c=129;
   for(int i=0;i<k;++i)if(h[i]<a){c=b;b=a;a=h[i];}
    else if(h[i]<b){c=b;b=h[i];}
    else c=std::min(c,h[i]);
   z=a+b+c;
  }else{
   std::sort(h.begin(),h.begin()+k);
   for(int i=0;i<k-use;++i)z+=h[i];
  }
  if(z<=cap)return true;
 }
 return false;
}

vector<array<int,4>> profiles[2];
int globalMask=0;
long long rankMasks[256]={};
long long min3=0, compatible[4]={};
int globalProfileMask(){
 int shortSide[128]={};
 vector<int> low;
 for(int y=1;y<128;y++){
  int c=std::popcount(unsigned(y)); // contributions of seven basis vectors; the origin contributes zero
  for(int i=0;i<Ecnt;i++)c+=chi(y,E[i]);
  shortSide[y]=std::min(c,13-c);
  if(shortSide[y]<3)return 0;
  if(shortSide[y]==3)low.push_back(y);
 }
 ++min3;
 int mask=0;
 for(int x=0;x<128&&mask!=255;x++){
  bool ok=true;for(int y:low)if(!chi(x,y)){ok=false;break;}
  if(!ok)continue;
  int t[7][2]={};
  for(int y=1;y<128;y++)++t[shortSide[y]][chi(x,y)];
  // Baseline s = 3 for 5-odd, s = 2 for 6-even, s = 3 for 6-odd.
  int a6=1+2*t[3][1]+t[4][0];
  int a7=2*t[4][1]+t[5][0];
  int a8=t[4][0]+2*t[5][1]+t[6][0];
  int a9=t[5][0]+t[6][0]+2*t[6][1];
  int energy=4*t[4][0]+4*t[5][0]+4*t[6][0];
  for(int d=0;d<2;d++)
   for(auto v:profiles[d]){
    int j=v[0]-a6,k=v[1]-a7;
    if(v[2]-a8!=k-2*j||v[3]-a9!=j-2*k||energy+16*(j+k)!=732)continue;
    int lo=std::max({0,j-t[5][1],k-t[6][1]});
    int hi=std::min({t[6][0],j,k});
    if(lo>hi)continue;
    const int shapes[4][4]={{3,15,0,48},{4,7,16,56},{4,7,0,120},{5,3,24,60}};
    for(int si=0;si<4;si++){
     const auto& sp=shapes[si];
     int f=sp[1];
     if(lo<=f&&f<=hi&&j+k-2*f==sp[2]&&t[4][0]+t[5][0]+t[6][0]-f==sp[3])
      mask|=1<<(d*4+si);
    }
   }
 }
 return mask;
}
long long scalarPassed=0, geometryPassed=0;
unsigned char masks[16][257][2];
bool b(int z){return z==12||z==-4||z==-20||z==-36;}
bool allow(int A,int t){return b(2*A-6*t)||b(-(2*A-6*t));}
void screen(F3 signedRow){
 ++tried;
 F3 a=neg(signedRow);
 int w=pc(a.p|a.n);
 int xr=0;
 for(int j=0;j<7;j++)if(pc((a.p|a.n)&C[1<<j].n)&1)xr|=1<<j;
 for(int k=w&1;k<=Kmax;k+=2){
  if(!want[k][w])continue;
  int seeds=3;
  for(int y=0;y<128&&seeds;y++){
   int A=pc(a.p^C[y].n)-pc(a.n^C[y].n);
   int parity=std::popcount(unsigned(xr&y))&1;
   seeds&=masks[k][128+A][parity];
  }
  if(!seeds)continue;
  ++scalarPassed;++totals[k];
  for(auto t:target[k][w]){
   if(!((globalMask>>(4*(t.dist==158)))&(t.d==3?1:t.d==4?(t.use==9||t.use==12?2:4):8)))continue;
   if(!enough(~(a.p|a.n),t.d,t.use,t.p))continue;
   ++geometryPassed;
   printf("live %d %d %d %d %d %d ",t.id,k,w,t.d,t.use,t.p);
   for(int i=0;i<Ecnt;i++)printf("%d ",E[i]);
   for(int i=0;i<Ecnt;i++)printf("%d ",1-2*(negcode>>i&1));
   printf("\n");
  }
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
  ++shapes;globalMask=globalProfileMask();++rankMasks[globalMask];if(globalMask&&!std::getenv("M19_UNSIGNED_ONLY"))sig(0,base);if(!(shapes%100000))fprintf(stderr,"shapes %lld eligible %lld\n",shapes,eligible);return;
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
 assert(argc==5);Ecnt=atoi(argv[1]);Kmax=atoi(argv[2]);
 FILE* f=fopen(argv[3],"r");assert(f);
 int k,w,d,use,p,id,dist;
 while(fscanf(f,"%d%d%d%d%d%d%d",&k,&w,&d,&use,&p,&id,&dist)==7){
  assert(0<=k&&k<=Kmax&&0<=w&&w<=128&&0<=d&&d<=5&&use>=1&&use<=1<<d);
  want[k][w]=true;needDim[d]=true;target[k][w].push_back({k,w,d,use,p,id,dist});
 }
 fclose(f);
 f=fopen(argv[4],"r");assert(f);array<int,4> a{};
 while(fscanf(f,"%d%d%d%d%d",&dist,&a[0],&a[1],&a[2],&a[3])==5)profiles[dist==158].push_back(a);
 fclose(f);assert(profiles[0].size()==9&&profiles[1].size()==7);
 assert(Ecnt>=2&&Ecnt<=7&&Kmax>=0&&Kmax<=15);
 for(int x=0;x<128;x++)for(int i=0;i<7;i++)rev[x]=(rev[x]<<1)|(x>>i&1);
 for(int y=0;y<128;y++)for(int x=0;x<128;x++)(std::popcount(unsigned(x&y))&1?C[y].n:C[y].p)|=U(1)<<x;
 base=C[0];for(int j=0;j<7;j++)base=base+C[1<<j];
 for(int k=0;k<=Kmax;k++)for(int a=-128;a<=128;a++)
  for(int n=0;n<=k;n++)if(allow(a,k-2*n))for(int j=0;j<2;j++)masks[k][128+a][j]|=1<<((n&1)^j);
 int expect[]={1,127,2667,11811,11811,2667};
 for(int d=2;d<=5;++d)if(needDim[d]){geom(d,1,1);assert(parts[d].size()==size_t(expect[d]));}
 assert(Ecnt==5);run(0,0, (1<<Ecnt)-2);
 for(int i=0;i<256;++i)if(rankMasks[i])fprintf(stderr,"ambient-rank-mask %d %lld\n",i,rankMasks[i]);
 printf("terminal size %d unsigned %lld signed %lld scalar %lld geometry %lld\n",8+Ecnt,shapes,tried,scalarPassed,geometryPassed);
 fprintf(stderr,"size %d shapes %lld signed rows %lld eligible %lld\n",8+Ecnt,shapes,tried,eligible);
 for(int k=0;k<=Kmax;k++)fprintf(stderr,"k=%d rows=%lld\n",k,totals[k]);
}

