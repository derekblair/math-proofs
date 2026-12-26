#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
struct Bits{U pos,neg;};
array<U,64>A{};
array<U,65> H{};
vector<int>D;
U universe;
Bits add(Bits b,U minus){
 U z=universe^(b.pos|b.neg);
 return {(z&~minus)|(b.neg&minus),(b.pos&~minus)|(z&minus)};
}
template<int k> void walk(int lo,Bits b){
 if constexpr(k==0)H[popcount(b.pos|b.neg)]++;
 else {
  int lim=D.size()-k;
  for(int j=lo;j<=lim;j++){
   U x=A[D[j]];
   walk<k-1>(j+1,add(b,x));
   walk<k-1>(j+1,add(b,universe^x));
  }
 }
}
int main(int argc,char**argv){
 assert(argc==3);int n=atoi(argv[1]),r=atoi(argv[2]),M=1<<r;
 assert(r>=3&&r<=6&&n>r&&n<=M);
 universe=M==64?~0ull:((1ull<<M)-1);
 Bits b{};
 for(int x=0;x<M;x++){
  for(int j=0;j<M;j++)if(popcount(unsigned(j&x))&1)A[x]|=1ull<<j;
  if(x==0||popcount(unsigned(x))==1)b=add(b,A[x]);else D.push_back(x);
 }
 switch(n-r-1){
  case 0:walk<0>(0,b);break;case 1:walk<1>(0,b);break;
  case 2:walk<2>(0,b);break;case 3:walk<3>(0,b);break;
  case 4:walk<4>(0,b);break;case 5:walk<5>(0,b);break;
  case 6:walk<6>(0,b);break;case 7:walk<7>(0,b);break;
  case 8:walk<8>(0,b);break;case 9:walk<9>(0,b);break;case 10:walk<10>(0,b);break;case 11:walk<11>(0,b);break;case 12:walk<12>(0,b);break;default:assert(false);
 }
 U all=0;for(U x:H)all+=x;
 cout<<"n "<<n<<" r "<<r<<" total "<<all<<endl;
 for(int i=0;i<=M;i++)if(H[i]&&i*64/M<=16)cout<<i*64/M<<' '<<H[i]<<'\n';
}
