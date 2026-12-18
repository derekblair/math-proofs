#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <vector>
#include <algorithm>
using U=uint64_t;using H=std::array<unsigned,33>;
static constexpr U K[6]={0x5555555555555555ull,0x3333333333333333ull,0x0f0f0f0f0f0f0f0full,0x00ff00ff00ff00ffull,0x0000ffff0000ffffull,0x00000000ffffffffull};
U move(U s,int r){
 for(int i=0;i<6;i++)if(r>>i&1){int k=1<<i;s=((s&K[i])<<k)|((s&~K[i])>>k);}
 return s;
}
std::array<int,64> der(U x){
 std::array<int,64> A{};
 for(int r=1;r<64;r++)A[r]=std::popcount(x&move(x,r));
 return A;
}
U bit(int x){return U(1)<<x;}
int main(int argc,char**argv){
 assert(argc==3);
 int v=std::atoi(argv[1]),w=std::atoi(argv[2]);
 assert(0<v&&v<64&&0<w&&w<64&&v!=w);
 std::array<int,64> mapping{0,v,w,v^w};
 U sp=bit(0)|bit(v)|bit(w)|bit(v^w);
 for(int d=1,h=4;d<64&&h<64;d++)if(!(sp&bit(d))){
  for(int i=0;i<h;i++){mapping[h+i]=mapping[i]^d;sp|=bit(mapping[h+i]);}
  h*=2;
 }
 assert(sp==~U(0));
 std::array<U,16> coset{};
 for(int j=0;j<16;j++)for(int i=0;i<4;i++)coset[j]|=bit(mapping[4*j+i]);
 std::vector<H> p29,p32;
 std::ifstream in("rank6-signatures-cpp.tsv");
 int n;
 while(in>>n){H h{};for(auto &i:h)in>>i; if(n==29)p29.push_back(h);else p32.push_back(h);}
 assert(p29.size()==2&&p32.size()==6);
 auto viable=[&](const auto&D,U C,int p,int v,const auto&signatures) {
  unsigned live=(1<<signatures.size())-1;
  H H0{};
  for(int r=1;r<64;r++){
   int h=D[r]+(p<0?0:v*int((C>>(p^r))&1));assert(h>=0&&h<33);
   unsigned k=++H0[h];
   for(size_t i=0;i<signatures.size();i++)if(k>signatures[i][h])live&=~(1u<<i);
   if(!live)return false;
  }
  return true;
 };
 constexpr int F=0x18e8, Q=0x0017;
 U A=0;for(int i=0;i<16;i++){if(F>>i&1)A|=15ull<<(4*i);if(Q>>i&1)A|=bit(4*i);}
 assert(std::popcount(A)==28);
 unsigned bases=0;uint64_t tested=0,subset32=0,subset29=0,good32=0,good29=0;U f32=0,f29=0;
 for(int x=0;x<16;x++)for(int y=x+1;y<16;y++)for(int z=y+1;z<16;z++)for(int w=z+1;w<16;w++){
  int sigma=x^y^z^w;if(!sigma)continue;bases++;
  unsigned H0=0;
  for(int i=0;i<8;i++)H0|=1u<<(x^((i&1)?(x^y):0)^((i&2)?(x^z):0)^((i&4)?(x^w):0));
  unsigned q=(1u<<x)|(1u<<y)|(1u<<z)|(1u<<w);
  int sites[4]={4*x,4*y,4*z,4*w};
  for(int v=0;v<16;v++)if(!(H0>>v&1)&&v<(v^sigma)){
   unsigned full=(H0^q)|(1u<<v)|(1u<<(v^sigma));
   U core=0;for(int j=0;j<16;j++)if(full>>j&1)core|=coset[j];
   for(int k=0;k<256;k++){
    U B=core;for(int j=0;j<4;j++)B|=bit(mapping[sites[j]+((k>>(2*j))&3)]);
    tested++;
    int i=std::popcount(A&B);
    if(i<10||i>12)continue;
    U D=~(A^B);auto h=der(D);
    if(i==12){subset32++;if(viable(h,D,-1,0,p32)){good32++;f32=B;if(std::getenv("DUMP"))printf("%d %016llx %016llx\n",32,(unsigned long long)B,(unsigned long long)D);}}
    else{
     U E=(i==10)?A^B:A&B;
     for(;E;E&=E-1){int z=std::countr_zero(E);subset29++;
      if(viable(h,D,z,i==10?2:-2,p29)){good29++;f29=B;U X=D^(1ull<<z);auto dc=der(X);
       assert(viable(dc,X,-1,0,p29));
       assert(std::popcount(X)==29);
       if(std::getenv("DUMP"))printf("%d %016llx %016llx\n",29,(unsigned long long)B,(unsigned long long)X);}
     }
    }
   }
  }
 }
 assert(bases==1680&&tested==1720320);
 printf("same L: exact B %llu C32 tried %llu feasible %llu last B %016llx; C29 tried %llu feasible %llu last B %016llx\n",
  (unsigned long long)tested,(unsigned long long)subset32,(unsigned long long)good32,(unsigned long long)f32,(unsigned long long)subset29,(unsigned long long)good29,(unsigned long long)f29);
}
