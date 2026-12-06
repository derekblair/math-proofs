#define ZERO_H_LIBRARY
#include "zero_h.cpp"
#include <set>
U xor64(U n,int z){
 if(z&1)n=((n&0x5555555555555555ull)<<1)|((n>>1)&0x5555555555555555ull);
 if(z&2)n=((n&0x3333333333333333ull)<<2)|((n>>2)&0x3333333333333333ull);
 if(z&4)n=((n&0x0f0f0f0f0f0f0f0full)<<4)|((n>>4)&0x0f0f0f0f0f0f0f0full);
 if(z&8)n=((n&0x00ff00ff00ff00ffull)<<8)|((n>>8)&0x00ff00ff00ff00ffull);
 if(z&16)n=((n&0x0000ffff0000ffffull)<<16)|((n>>16)&0x0000ffff0000ffffull);
 if(z&32)n=(n<<32)|(n>>32);
 return n;
}
struct Mode{unsigned mm;vector<array<uint8_t,3>> v;};
vector<Mode> thirdModes;
using Sh=array<array<U,16>,4>;
struct ArmB{F f;C c;Sh shifts;};
struct Arm{F f;C c;Sl a;array<int,4>sa,sb;vector<ArmB> b;};
vector<Arm> arm;
Sh prepare(Sl b){
 Sh s{};
 for(int y=0;y<4;y++)for(int t=0;t<16;t++)s[y][t]=xor64(b.a[y],4*t);
 return s;
}
#ifndef VV555_LIBRARY
int main(int argc,char**argv){
 if(argc!=4)return 2;
 init();initC();
 ifstream min(argv[2]);unsigned u;string row;
 set<F> exactSmall;int pal[4]={0,3,1,2},un[4]={0,2,3,1};
 while(min>>hex>>u){
  getline(min,row);F z;
  for(;u;u&=u-1){
   int k=countr_zero(u),a=un[k&3],b=un[k>>2];
   z.set((16*((a>>1)*4+(b>>1)*8))+((a&1)*4+(b&1)*8));
  }
  F x,y;x.set(1);y.set(2);
  exactSmall.insert(combine(combine(x,y),z));
  exactSmall.insert(combine(combine(x,z),y));
  exactSmall.insert(combine(combine(y,z),x));
 }
 for(auto f:exactSmall){
  Mode a{};
  each(f,[&](int z){
   int p=z>>4,v=z&15;array<int,4> c;
   for(int i=0;i<4;i++)c[i]=pal[2*(p>>i&1)+(v>>i&1)];
   a.mm|=1u<<(c[0]+4*c[1]);a.v.push_back({uint8_t(c[0]),uint8_t(c[1]),uint8_t(c[2]+4*c[3])});
  });thirdModes.push_back(move(a));
 }
 cerr<<"Skeletal lower modes "<<thirdModes.size()<<endl;
 int to[5][5]{};vector<int> fix;
 for(int p=0;p<120;p++){
  int b=0,t=0;for(;pm[p][1<<b]!=16;b++){}
  for(;pm[p][1<<t]!=1;t++){}
  to[b][t]=p;
  if(b==4&&t==0)fix.push_back(p);
 }
 ifstream in(argv[1]);F f;C c;
 while(in>>hex>>f.b[0]>>f.b[1]>>f.b[2]>>f.b[3]){
  for(int j=0;j<16;j++){int z;in>>z;c.a[j]=z;}
  if(support(f)!=31||hats(f)||!cabs(f))continue;
  unordered_set<F,Hash> seen;
  for(int k=0;k<5;k++)for(int m=0;m<5;m++)if(k!=m){
   int p=to[k][m];if(ub(get(c,1<<k))<3)continue;
   auto r=tr(f,pl[p]);if(seen.contains(r))continue;
   bool reject=false;
   for(unsigned V=cabs(r);V;V&=V-1)if(popcount(unsigned(countr_zero(V)))&1)reject=true;
   if(reject)continue;
   auto cc=cp(c,p);
   Arm a{r,cc,makeSl(r,0),{},{},{}};
   for(int j:fix){
    auto f1=tr(r,pl[j]);if(!seen.insert(f1).second)continue;
    a.b.push_back({f1,cp(cc,j),prepare(makeSl(f1,1))});
   }
   for(int i=0;i<4;i++){
    a.sa[i]=popcount(a.a.a[i]);a.sb[i]=popcount(a.b[0].shifts[i][0]);
   }
   arm.push_back(move(a));
  }
 }
 cerr<<"Large oriented VV-only shapes "<<arm.size()<<" permutations "<<fix.size()<<endl;
 ofstream out(argv[3]);uint64_t pairs=0,sizes=0,vars=0,fail=0;
 for(int i=0;i<arm.size();i++)for(int j=0;j<=i;j++){
  auto const&A=arm[i];auto const&B=arm[j];pairs++;
  unsigned g=0,must=0;
  for(int x=0;x<4;x++)for(int y=0;y<4;y++)if(A.sa[x]+B.sb[y]>64)g|=1u<<(x+4*y);
  for(int s=0;s<thirdModes.size();s++)if(!(g&thirdModes[s].mm))must|=1u<<s;
  if(!must)continue;sizes++;
  for(auto const& b:B.b){
   vars++;
   for(unsigned v=must;v;v&=v-1){
    int k=countr_zero(v);bool ok=false;
    for(auto [x,y,t]:thirdModes[k].v)if(A.a.a[x]&b.shifts[y][t]){ok=true;break;}
    if(ok)continue;
    fail++;
    if(fail<=1000){
     for(auto v:A.f.b)out<<hex<<v<<" ";for(auto v:b.f.b)out<<hex<<v<<" ";
     out<<dec<<k<<endl;
    }
   }
  }
 }
 cerr<<"END pairs "<<pairs<<" sizepossible "<<sizes<<" literal variants "<<vars<<" unmatched lower-profile modes "<<fail<<endl;
}

#endif
