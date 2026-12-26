#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=uint32_t;
struct Bits{U p,n;};
Bits upd(Bits a,U m){U z=65535u^(a.p|a.n);return {(z&~m)|(a.n&m),(a.p&~m)|(z&m)};}
struct Shape{U support,neg;};
array<U,16>M{};
int main(int argc,char**argv){
 assert(argc==3);int n=atoi(argv[1]),cap=atoi(argv[2]);
 int k=0;
 while((k&1)!=(n&1) || 31*k*k<32*n-n*n)k++;
 int max_b=(n-k)/2;
 for(int x=0;x<16;x++)for(int j=0;j<16;j++)if(popcount(unsigned(j&x))&1)M[x]|=1u<<j;
 set<pair<U,U>> all;
 for(int b=1;b<=max_b;b++){
  int a=n-b;
  if(a>16)continue;
  map<U,vector<Shape>> bank;
  auto outside=[&](auto&& self,int i,int d,Bits q,U S,U neg)->void{
   if(!d){U F=q.p|q.n;if(popcount(F)<=cap)bank[F].push_back({S,neg});return;}
   for(;i<=16-d;i++){
    self(self,i+1,d-1,upd(q,M[i]),S|(1u<<i),neg);
    self(self,i+1,d-1,upd(q,65535u^M[i]),S|(1u<<i),neg|(1u<<i));
   }
  };
  outside(outside,1,b-1,{65535,0},1,0);
  if(bank.empty())continue;
  Bits init{};U base=0;vector<int>D;
  for(int x=0;x<16;x++)if(popcount(unsigned(x))<=1){init=upd(init,M[x]);base|=1u<<x;}else D.push_back(x);
  auto inside=[&](auto&& self,int i,int d,Bits q,U S,U neg)->void{
   if(!d){
    U F=q.p|q.n;int z=popcount(F);if(z>cap)return;
    for(auto&[B,L]:bank)if(2*(z+popcount(B))-3*popcount(F&B)<=cap)
     for(auto [T,s]:L)all.emplace(S|(T<<16),neg|(s<<16));
    return;
   }
   for(;i<=(int)D.size()-d;i++){
    int x=D[i];
    self(self,i+1,d-1,upd(q,M[x]),S|(1u<<x),neg);
    self(self,i+1,d-1,upd(q,65535u^M[x]),S|(1u<<x),neg|(1u<<x));
   }
  };
  inside(inside,0,a-5,init,base,0);
 }
 cerr<<"n "<<n<<" maximum small side "<<max_b<<", "<<all.size()<<" distinct normalized signed shapes"<<endl;
 for(auto [x,y]:all)cout<<x<<' '<<y<<'\n';
}
