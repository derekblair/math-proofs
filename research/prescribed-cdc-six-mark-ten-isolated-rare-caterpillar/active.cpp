#include <cstdint>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
constexpr int N=6,D=1<<17;
constexpr array<int,7>P{1,3,9,27,81,243,729};
array<array<uint32_t,2048>,729> F;
int main(){
 for(int m=0;m<2048;m++){
  int q=0;
  auto go=[&](auto self,int h,int i,int v)->void{
   if(i==6){F[v][m]+=D>>(6+popcount(unsigned(m)));return;}
   for(int a=1;a<=3;a++)if(a!=h){
    int b=a^h;
    for(int w=1;w<=3;w++)if((w!=a)==bool(m>>(5+i)&1)){
     if(i==5)self(self,b,6,v+(w-1)*P[i]);
     else for(int z=1;z<=3;z++)if((z!=b)==bool(m>>i&1))self(self,z,i+1,v+(w-1)*P[i]);
    }
   }
  };
  go(go,1,0,0);for(auto&r:F)q+=r[m];assert(q==D);
 }
 int a,b,c,d,B;string s;
 while(cin>>a>>b>>c>>d>>s>>B){
  if(b!=7||!(d==5||d==6))continue;
  array<int,6> Q{0,1,2,3,4,5};
  uint32_t m0=0,ma=0;
  array<uint32_t,12> strongest{};
  constexpr array<int,11>T{1,3,9,27,81,243,729,2187,6561,19683,59049};
  constexpr int TS=177147;
  vector<int> pivot(TS),Bmask(TS),count(TS);
  for(int i=0;i<TS;i++){
   int k=i;
   for(int j=0;j<11;j++){
    int q=k%3;k/=3;
    if(q){count[i]++;if(q==1)Bmask[i]|=1<<j;else pivot[i]=T[j];}
   }
  }
  vector<uint32_t> over(TS);
  do{
   array<uint32_t,2048>C{};
   for(int v=0;v<729;v++){
    int z=0,x=v;
    for(int i=0;i<6;i++)z+=(x%3)*P[Q[i]],x/=3;
    if(s[z]=='1')for(int i=0;i<2048;i++)C[i]+=F[v][i];
   }
   for(int i=0;i<2048;i++){ma=max(ma,C[i]);if(i<32)m0=max(m0,C[i]);}
   for(int i=0;i<TS;i++){
    int b=pivot[i];
    over[i]=b?(over[i-b]+over[i-2*b])/2:C[Bmask[i]]<<11;
    strongest[count[i]]=max(strongest[count[i]],over[i]);
   }
  }while(next_permutation(Q.begin(),Q.end()));
  cout<<a<<" "<<b<<" "<<c<<" "<<d<<endl;
  for(int i=0;i<=11;i++)cout<<i<<" "<<strongest[i]<<"/"<<(D<<11)<<" "<<double(strongest[i])/(D<<11)<<"\n";
 }
}
