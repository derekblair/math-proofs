#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
using U=uint64_t;using V=std::array<int,64>;
int S(int n){for(int t:{6,-2,-10,-18}){if(n==t)return 1;if(n==-t)return -1;}return 0;}
int C(int x,int y){return 1-2*(std::popcount(unsigned(x&y))&1);}
int main(int ac,char**av){
 assert(ac==3);int p=atoi(av[1]),flip=atoi(av[2]);assert(0<=flip&&flip<=1&&(p==3||p==5||p==7||p==9||p==11));
 int n=flip?p:14-p;assert(n<=7||p==7);
 char tag[8];assert(scanf("%7s",tag)==1);V F{},A{};
 for(auto& a:F)assert(scanf("%d",&a)==1);
 for(auto& a:A)assert(scanf("%d",&a)==1);
 std::array<U,64>P{};U all=0;
 for(int x=0;x<64;x++)if(F[x]){
  all|=U(1)<<x;
  for(int y=0;y<64;y++)if(F[x]*C(x,y)>0)P[y]|=U(1)<<x;
 }
 std::array<unsigned,64> allow{};
 std::array<int,64> ord{};
 for(int y=0;y<64;y++){
  ord[y]=y;
  for(int i=0;i<=n;i++)for(int j=0;j<=14-n;j++){
   int t=2*i-n,u=2*j-(14-n),c=flip?t:u,d=flip?u:t;
   int s=S(A[y]-3*(c+d));
   if(s&&S(-3*(c-d))==s)allow[y]|=1u<<i;
  }
 }
 std::stable_sort(ord.begin(),ord.end(),[&](int a,int b){return std::popcount(allow[a])<std::popcount(allow[b]);});
 unsigned long long tried=0,kept=0;
 auto scan=[&](auto self,U rem,U pick,int toGo)->void{
  if(!toGo){
   tried++;
   for(int y:ord)if(!(allow[y]>>std::popcount(P[y]&pick)&1))return;
   ++kept;
   for(int y=0;y<64;y++)printf("%s%d",y?" ":"",2*std::popcount(P[y]&pick)-n);
   puts("");return;
  }
  while(std::popcount(rem)>=toGo){
   U one=rem&-rem;rem^=one;
   self(self,rem,pick|one,toGo-1);
  }
 };
 scan(scan,all,0,n);
 fprintf(stderr,"k14 transverse p %d fixed-active %d fixed-count %d exhaustive %llu banks %llu\n",p,flip,n,tried,kept);
}
