#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdio>
#include <vector>
int mod(int x){return (x%3+3)%3;}
int chi(int a,int b){return 1-2*(std::popcount(unsigned(a&b))&1);}
int main(){
 for(int in:{0,1})for(int a=0;a<3;a++)for(int b=0;b<3;b++){
  int size=0;
  for(int t=0;t<4;t++)size+=mod(a+in*(chi(1,t)+chi(2,t))+b*chi(3,t))!=0;
  assert(size>=in);
  if(mod(a-b))assert(size-in>=2);
 }
 unsigned edge=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)edge|=1u<<((i==5?0:1<<i)^(j==5?0:1<<j));
 assert(std::popcount(edge)==15);
 unsigned target3=1u|(1u<<31), desired=edge|target3;
 assert(std::popcount(desired)==17);
 // Classify the two-point g differences with all possible separations
 // and both relative signs, before reducing the sole exceptional shape.
 int exception=0;
 for(int d=1;d<32;d++)for(int sign:{1,-1}){
  unsigned H=0;
  for(int y=0;y<32;y++)if(mod(1+sign*chi(d,y)))H|=1u<<y;
  assert(std::popcount(H)==16);
  int floor=33-2*std::popcount(H&desired);
  if(floor<=12){
   assert(sign==1&&((std::popcount(unsigned(d))==1)||d==31));
   assert(floor==11);exception++;
  }
 }
 assert(exception==6);
 std::array<int,32> v0{},v3{},minimum{};
 struct Pair{int a,b;unsigned cost;};
 std::array<std::array<Pair,3>,32> option{};
 int totalLower=0;
 for(int y=0;y<32;y++){
  int g=mod(1+chi(1,y));int l=edge>>y&1,r=target3>>y&1;int lo=10;
  for(int b=0;b<3;b++){
   int a=mod(b+g);
   int cost=(a!=0?(l?0:1):(l?2:0))+(b!=0?(r?0:1):(r?2:0));
   option[y][b]={a,b,unsigned(cost)};lo=std::min(lo,cost);
  }
  minimum[y]=lo;totalLower+=lo;
 }
 assert(totalLower==11);
 unsigned long long tried=0,valid=0;std::array<unsigned,129> size{};
 auto run=[&](auto&&self,int y,int left)->void{
  if(y==32){
   int points=0;
   for(int x=0;x<32;x++){
    int a=0,b=0;
    for(int z=0;z<32;z++){a+=chi(x,z)*v0[z];b+=chi(x,z)*v3[z];}
    a=mod(2*a);b=mod(2*b); // 32 inverse modulo three is 2.
    assert(mod(a-b)==(x==0||x==1));
    int k=chi(31,x)==1;
    for(int t=0;t<4;t++)points+=mod(a+k*(chi(1,t)+chi(2,t))+b*chi(3,t))!=0;
   }
   assert(points<=128);size[points]++;tried++;
   if(points==21){valid++;}
   return;
  }
  for(auto ab:option[y]){
   int excess=int(ab.cost)-minimum[y];if(excess>left)continue;
   v0[y]=ab.a;v3[y]=ab.b;
   self(self,y+1,left-excess);
  }
 };
 run(run,0,12-totalLower);
 printf("exceptional directions %d assignments %llu size21 %llu\n",exception,tried,valid);
 for(int i=0;i<=128;i++)if(size[i])printf("%d:%u ",i,size[i]);
 puts("");
}
