// Exact transversal postings for one variable signed-zero support site.
 // K14, p active, either fixed side; disjoint parity shards.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using U=std::uint64_t;
using V=std::array<int,64>;
int C(int x,int y){return 1-2*(std::popcount(unsigned(x&y))&1);}
int S(int a){for(int b:{6,-2,-10,-18}){if(a==b)return 1;if(a==-b)return -1;}return 0;}
void H(V& a){for(int b=1;b<64;b*=2)for(int x=0;x<64;x++)if(!(x&b)){
 int g=a[x],h=a[x|b];a[x]=g+h;a[x|b]=g-h;}}
struct Bucket{
 std::vector<U> masks,post;
 std::array<std::array<unsigned,512>,64> sizes{};
 std::array<int,64> slot{};
 size_t words=0;
 void finish(const std::array<U,64>& P,const std::array<int,12>& sel){
  slot.fill(-1);for(int j=0;j<12;j++)slot[sel[j]]=j;
  words=(masks.size()+63)/64;post.resize(12*9*words);
  for(size_t i=0;i<masks.size();i++)for(int j=0;j<12;j++){
   int y=sel[j];
   unsigned k=std::popcount(P[y]&masks[i]);
   post[(j*9+k)*words+i/64]|=U(1)<<(i%64);
   ++sizes[y][1u<<k];
  }
  for(int y:sel)for(unsigned x=1;x<512;x++)
   if(x&(x-1))sizes[y][x]=sizes[y][x&-x]+sizes[y][x&(x-1)];
 }
 U hit(int y,unsigned allowed,size_t j)const {
  U r=0;
  for(;allowed;allowed&=allowed-1)r|=post[(slot[y]*9+std::countr_zero(allowed))*words+j];
  return r;
 }
};
int main(int ac,char**av){
 assert(ac==8);
 int p=std::atoi(av[3]),side=std::atoi(av[4]),fixedZero=std::atoi(av[5]);
 int shard=std::atoi(av[6]),ns=std::atoi(av[7]);assert(0<=shard&&shard<ns&&128%ns==0);
 assert(0<p&&p<14&&p%2==1&&(side==0||side==1)&&(fixedZero==0||fixedZero==1));
 int fs=side?p:14-p,m=14-fs-1;
 assert(m==4||m==6||m==8);
 std::ifstream base(av[1]),fb(av[2]);V F{},A{};std::string lab,line;
 assert(bool(base>>lab)&&lab=="rep"&&fb);
 U on=0;std::array<U,64>P{},ch{};
 for(int x=0;x<64;x++){
  assert(bool(base>>F[x])&&std::abs(F[x])<=1);
  if(F[x])on|=U(1)<<x;
  for(int y=0;y<64;y++){
   if(F[x]*C(x,y)>0)P[y]|=U(1)<<x;
   if(C(x,y)>0)ch[x]|=U(1)<<y;
  }
 }
 for(int& a:A)assert(bool(base>>a));
 std::vector<Bucket> bank(128);
 auto key=[&](int x){return x|((F[x]<0)<<6);};
 auto build=[&](auto r,U rem,U sel,int n,int id)->void{
  if(!n){if(id%ns==shard)bank[id].masks.push_back(sel);return;}
  while(std::popcount(rem)>=n){
   auto x=std::countr_zero(rem);U b=U(1)<<x;rem^=b;r(r,rem,sel|b,n-1,id^key(x));
  }
 };
 build(build,on,0,m,0);
 std::array<int,64> order{};for(int y=0;y<64;y++)order[y]=y;
 std::stable_sort(order.begin(),order.end(),[&](int x,int y){return std::abs(A[x])>std::abs(A[y]);});
 std::array<int,12> sel{};std::copy_n(order.begin(),12,sel.begin());
 size_t baked=0;
 for(int i=shard;i<128;i+=ns){bank[i].finish(P,sel);baked+=bank[i].masks.size();}
 if(ns==1){
  U n=1;int w=std::popcount(on);for(int j=1;j<=m;j++)n=n*(w-j+1)/j;
  assert(baked==n);
 }
 struct ZZ{int x,s,code;U plus;};
 std::vector<ZZ> zero;
 for(int x=0;x<64;x++)if(!F[x])for(int s:{-1,1})
  zero.push_back({x,s,x|((s<0)<<6),s>0?ch[x]:~ch[x]});
 assert(zero.size()==46);
 U modes=0,pairs=0,filtered=0,joins=0,mass=0,pins=0;
 while(std::getline(fb,line)){
  V cv{},c{};int x,v,n=0,nzero=0,g=64;char sep;
  std::istringstream is(line);
  while(is>>x>>sep>>v){
   assert(0<=x&&x<64&&sep==':'&&std::abs(v)==1&&(!F[x]||F[x]==v)&&!cv[x]);cv[x]=v;n++;nzero+=!F[x];g^=x|((v<0)<<6);
  }
  assert(is.eof()&&n==fs&&nzero==fixedZero);++modes;c=cv;H(c);
  std::array<std::array<unsigned,3>,64> ok{};
  for(int y=0;y<64;y++)for(int zz=0;zz<3;zz+=2)for(int j=0;j<=m;j++){
   int a=2*j-m+zz-1,c0=side?c[y]:a,d0=side?a:c[y],s=S(A[y]-3*(c0+d0));
   if(s&&S(-3*(c0-d0))==s)ok[y][zz]|=1u<<j;
  }
  for(const auto& z:zero){
   if((g^z.code)%ns!=shard)continue;
   auto& b=bank[g^z.code];
   ++pairs;
   std::array<unsigned,64> opts{};
   std::array<std::pair<unsigned,int>,4> best{};
   for(auto& a:best)a={~0u,0};
   bool possible=true;
   for(int y=0;y<64;y++){
    int zz=(z.plus>>y&1u)?2:0;
    unsigned op=ok[y][zz];opts[y]=op;
    if(!op){possible=false;break;}
    if(b.slot[y]<0)continue;
    unsigned n=b.sizes[y][op];
    if(!n){possible=false;break;}
    if(n>=best.back().first)continue;
    size_t j=best.size()-1;
    for(;j&&n<best[j-1].first;--j)best[j]=best[j-1];
    best[j]={n,y};
   }
   if(!possible)continue;
   auto visit=[&](U mask){
    ++filtered;V w{},bits{};int align=0;
    for(int y=0;y<64;y++){
     int j=std::popcount(P[y]&mask);if(!(opts[y]>>j&1))return;
     int zz=(z.plus>>y&1u)?2:0;
     int a=2*j-m+zz-1,c0=side?c[y]:a,d0=side?a:c[y];
     w[y]=S(A[y]-3*(c0+d0));assert(w[y]);bits[y]=w[y]<0;
     align+=w[y]*c0;
    }
    ++joins;if(align!=8*p)return;++mass;
    for(int b=1;b<64;b*=2)for(int x=0;x<64;x++)if(x&b)bits[x]^=bits[x^b];
    for(unsigned x=0;x<64;x++)if(std::popcount(x)>2&&bits[x])return;
    H(w);
    V av{};
    for(int x=0;x<64;x++){
     av[x]=x==z.x?z.s:(mask>>x&1)?F[x]:0;
     int v=side?cv[x]:av[x];
     if(std::abs(w[x])!=8||(v&&w[x]!=8*v))return;
    }
    ++pins;std::cout<<"pin 14 64 0";
    const V& act=side?cv:av;const V& ina=side?av:cv;
    for(int x=0;x<64;x++)if(act[x])std::cout<<' '<<x<<':'<<act[x];
    for(int x=0;x<64;x++)if(ina[x])std::cout<<' '<<(x+64)<<':'<<ina[x];
    std::cout<<'\n';
   };
   for(size_t i=0;i<b.words;i++){
    U hit=~U(0);
    for(auto [size,y]:best){hit&=b.hit(y,opts[y],i);if(!hit)break;}
    for(;hit;hit&=hit-1){size_t j=64*i+std::countr_zero(hit);assert(j<b.masks.size());visit(b.masks[j]);}
   }
  }
  if(modes%128==0)std::cerr<<"progress "<<modes<<' '<<pairs<<' '<<joins<<' '<<pins<<'\n';
 }
 if(ns==1)assert(pairs==46*modes);
 std::cerr<<"shard "<<shard<<" of "<<ns<<" modes "<<modes<<" bank "<<baked<<" signed-zero pairs "<<pairs<<" posting hits "<<filtered
          <<" joins "<<joins<<" mass "<<mass<<" pins "<<pins<<'\n';
}
