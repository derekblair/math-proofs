#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
int e;
std::array<unsigned,8> U{};
using Row=std::array<int,128>;
std::array<long long,8> totals{};
long long num=0;
bool allowed(int x){int a=std::abs(x);return a==4||a==12||a==20||a==36;}
void H(Row& v){
 for(int s=1;s<128;s*=2)for(int b=0;b<128;b+=2*s)
  for(int j=b;j<b+s;j++){int a=v[j],c=v[j+s];v[j]=a+c;v[j+s]=a-c;}
}
void leaf(){
 for(int i=0;i<e;i++)if(std::popcount(U[i])<2||std::find(U.begin(),U.begin()+i,U[i])!=U.begin()+i)return;
 for(unsigned s=0;s<(1u<<e);s++){
   Row A{};
   for(unsigned x=0;x<128;x++){
     int v=8-2*std::popcount(x);
     for(int i=0;i<e;i++)v+=1-2*((std::popcount(x&U[i])^(s>>i))&1);
     A[x]=(v%3+4)%3-1;
   }
   H(A);++num;
   totals[0]+=std::all_of(A.begin(),A.end(),[](int a){return allowed(2*a);});
 }
}
void rec(int j,unsigned prev){
 if(j==7){leaf();return;}
 for(unsigned s=prev;s<(1u<<e);s++){
  for(int i=0;i<e;i++)if(s>>i&1)U[i]|=1u<<j;
  rec(j+1,s);
  for(auto& x:U)x&=~(1u<<j);
 }
}
int main(){
 e=4;rec(0,0);
 assert(num==1602704 && totals[0]==0);
 std::printf("Twelve-point zero-correction rows: %lld normalized, %lld pass.\n",num,totals[0]);
}
