// Bounded memory literal enumeration of the smaller signed transverse side.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
using U=std::uint64_t;
using V=std::array<int,64>;
int S(int a){for(int b:{6,-2,-10,-18}){if(a==b)return 1;if(a==-b)return -1;}return 0;}
int C(int x,int y){return 1-2*(std::popcount(unsigned(x&y))&1);}
U choose(int n,int k){if(k<0||k>n)return 0;U r=1;for(int j=1;j<=k;j++)r=r*(n-j+1)/j;return r;}
int main(int ac,char**av){
 assert(ac==6);int K=std::atoi(av[1]),q=std::atoi(av[2]),p=std::atoi(av[3]),a=std::atoi(av[4]);
 assert(8<=K&&K<=18&&0<=a&&a<=p&&a<=q&&q-a<=K-p);
 std::ifstream f(av[5]);std::string t;assert(bool(f>>t)&&t=="rep");
 V F{},A{};U support=0;std::array<U,64> P{},charPlus{};
 for(int x=0;x<64;x++){
  assert(bool(f>>F[x])&&std::abs(F[x])<=1);if(F[x])support|=U(1)<<x;
  for(int y=0;y<64;y++){
   if(C(x,y)==1)charPlus[y]|=U(1)<<x;
   if(F[x]*C(x,y)==1)P[y]|=U(1)<<x;
  }
 }
 for(int& x:A)assert(bool(f>>x));
 int w=std::popcount(support),e=64-w;
 int n=K-p,b=q-a;
 U costA=choose(w,p-a)*choose(e,a)*(U(1)<<a),costD=choose(w,n-b)*choose(e,b)*(U(1)<<b);
 assert(costA&&costD);bool active=costA<costD;
 int z=active?a:b,m=active?p:n,Z=active?b:a,M=K-m;
 std::array<unsigned,64> allow{};
 std::array<int,64> ord{};
 for(int y=0;y<64;y++){
  ord[y]=y;int plus=std::popcount(P[y]),minus=w-plus;
  int lo=std::max(0,M-Z-minus),hi=std::min(M-Z,plus)+Z;
  for(int j=0;j<=m;j++)for(int k=lo;k<=hi;k++){
   int x=2*j-m,d=2*k-M;
   int c=active?x:d;d=active?d:x;
   int s=S(A[y]-3*(c+d));
   if(s&&S(-3*(c-d))==s)allow[y]|=1u<<j;
  }
 }
 std::stable_sort(ord.begin(),ord.end(),[&](int x,int y){return std::popcount(allow[x])<std::popcount(allow[y]);});
 U seen=0,keep=0;
 auto zeros=[&](auto rec,U sel,U rem,U pos,U neg,int need)->void{
  if(!need){
   ++seen;
   for(int y:ord){
    int j=std::popcount(sel&P[y])+std::popcount(pos&charPlus[y])+std::popcount(neg&~charPlus[y]);
    if(!(allow[y]>>j&1))return;
   }
   ++keep;bool first=true;
   for(U x=sel|pos|neg;x;x&=x-1){
    unsigned i=std::countr_zero(x);int s=F[i]?F[i]:(pos>>i&1)?1:-1;
    std::cout<<(first?"":" ")<<i<<':'<<s;first=false;
   }
   std::cout<<'\n';return;
  }
  while(std::popcount(rem)>=need){
   U one=rem&-rem;rem^=one;
   rec(rec,sel,rem,pos|one,neg,need-1);
   rec(rec,sel,rem,pos,neg|one,need-1);
  }
 };
 auto nonzero=[&](auto rec,U sel,U rem,int need)->void{
  if(!need){zeros(zeros,sel,~support,0,0,z);return;}
  while(std::popcount(rem)>=need){U one=rem&-rem;rem^=one;rec(rec,sel|one,rem,need-1);}
 };
 nonzero(nonzero,0,support,m-z);
 assert(seen==(active?costA:costD));
 std::cerr<<"p "<<p<<" a "<<a<<" fixed-active "<<active<<" fixed-count "<<m<<" fixed-zero "<<z
          <<" exhaustive "<<seen<<" banks "<<keep<<'\n';
}
