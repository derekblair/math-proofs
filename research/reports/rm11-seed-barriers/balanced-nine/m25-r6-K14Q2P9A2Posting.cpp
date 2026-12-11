// Exact fixed inactive bank (five nonzero sites), variable active bank
// (seven nonzero and two signed zero sites), with selected frequency postings.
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
 std::array<std::array<unsigned,256>,64> sizes{};
 std::array<int,64> slot{};
 size_t words=0;
 void finish(const std::array<U,64>& P,const std::array<int,24>& sel){
  slot.fill(-1);for(int j=0;j<24;j++)slot[sel[j]]=j;
  words=(masks.size()+63)/64;post.resize(24*8*words);
  for(size_t i=0;i<masks.size();i++)for(int j=0;j<24;j++){
   int y=sel[j];
   unsigned k=std::popcount(P[y]&masks[i]);
   post[(j*8+k)*words+i/64]|=U(1)<<(i%64);
   ++sizes[y][1u<<k];
  }
  for(int y:sel)for(unsigned x=1;x<256;x++)
   if(x&(x-1))sizes[y][x]=sizes[y][x&-x]+sizes[y][x&(x-1)];
 }
 U hit(int y,unsigned allowed,size_t j)const {
  U r=0;
  for(;allowed;allowed&=allowed-1)r|=post[(slot[y]*8+std::countr_zero(allowed))*words+j];
  return r;
 }
};
int main(int ac,char**av){
 assert(ac==3);std::ifstream base(av[1]),fb(av[2]);V F{},A{};std::string lab,line;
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
  if(!n){bank[id].masks.push_back(sel);return;}
  while(std::popcount(rem)>=n){
   auto x=std::countr_zero(rem);U b=U(1)<<x;rem^=b;r(r,rem,sel|b,n-1,id^key(x));
  }
 };
 build(build,on,0,7,0);
 std::array<int,64> order{};for(int y=0;y<64;y++)order[y]=y;
 std::stable_sort(order.begin(),order.end(),[&](int x,int y){return std::abs(A[x])>std::abs(A[y]);});
 std::array<int,24> sel{};std::copy_n(order.begin(),24,sel.begin());
 size_t baked=0;
 for(auto& b:bank){b.finish(P,sel);baked+=b.masks.size();}
 assert(baked==22481940);
 struct ZZ{int x,z,s,t,code;U plus,minus;};
 std::vector<ZZ> zero;
 for(unsigned x=0;x<64;x++)if(!F[x])for(unsigned z=x+1;z<64;z++)if(!F[z])
  for(int s:{-1,1})for(int t:{-1,1}){
   U b=s>0?ch[x]:~ch[x],c=t>0?ch[z]:~ch[z];
   zero.push_back({int(x),int(z),s,t,int(x^z)|(((s<0)^(t<0))<<6),b&c,~b&~c});
  }
 assert(zero.size()==1012);
 U modes=0,pairs=0,filtered=0,joins=0,mass=0,pins=0;
 while(std::getline(fb,line)){
  V cv{},c{};int x,v,n=0,g=64;char sep;
  std::istringstream is(line);
  while(is>>x>>sep>>v){
   assert(0<=x&&x<64&&sep==':'&&F[x]&&F[x]==v&&!cv[x]);cv[x]=v;n++;g^=key(x);
  }
  assert(is.eof()&&n==5);++modes;c=cv;H(c);
  std::array<std::array<unsigned,3>,64> ok{};
  for(int y=0;y<64;y++)for(int zz=0;zz<3;zz++)for(int j=0;j<=7;j++){
   int a=2*j-7+2*zz-2,s=S(A[y]-3*(a+c[y]));
   if(s&&S(-3*(a-c[y]))==s)ok[y][zz]|=1u<<j;
  }
  for(const auto& z:zero){
   auto& b=bank[g^z.code];
   ++pairs;
   std::array<unsigned,64> opts{};
   std::array<std::pair<unsigned,int>,4> best{};
   for(auto& a:best)a={~0u,0};
   bool possible=true;
   for(int y=0;y<64;y++){
    int zz=(z.plus>>y&1u)?2:(z.minus>>y&1u)?0:1;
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
     int zz=(z.plus>>y&1u)?2:(z.minus>>y&1u)?0:1;
     int a=2*j-7+2*zz-2;
     w[y]=S(A[y]-3*(a+c[y]));assert(w[y]);bits[y]=w[y]<0;
     align+=w[y]*a;
    }
    ++joins;if(align!=72)return;++mass;
    for(int b=1;b<64;b*=2)for(int x=0;x<64;x++)if(x&b)bits[x]^=bits[x^b];
    for(unsigned x=0;x<64;x++)if(std::popcount(x)>2&&bits[x])return;
    H(w);
    V av{};
    for(int x=0;x<64;x++){
     av[x]=x==z.x?z.s:x==z.z?z.t:(mask>>x&1)?F[x]:0;
     if(std::abs(w[x])!=8||(av[x]&&w[x]!=8*av[x]))return;
    }
    ++pins;std::cout<<"pin 14 64 0";
    for(int x=0;x<64;x++)if(av[x])std::cout<<' '<<x<<':'<<av[x];
    for(int x=0;x<64;x++)if(cv[x])std::cout<<' '<<(x+64)<<':'<<cv[x];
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
 assert(pairs==1012*modes);
 std::cerr<<"modes "<<modes<<" bank "<<baked<<" signed-zero pairs "<<pairs<<" posting hits "<<filtered
          <<" joins "<<joins<<" mass "<<mass<<" pins "<<pins<<'\n';
}
