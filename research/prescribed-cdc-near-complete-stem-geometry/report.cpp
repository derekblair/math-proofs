#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using F=array<int,14>;
constexpr uint64_t Unit=1<<20,Den=3*Unit;
vector<F> duals;
uint64_t basic(int k,int x,int m){
 if(!k)return Den;
 if(k==1)return Unit;
 return Unit >> (k-2+(bool(x)||k>=3&&popcount(unsigned(m))==1));
}
uint64_t basic(const F &d){
 int k=0,x=0,m=0;
 for(int c:d)if(c)k++,x^=c,m|=1<<c;
 return basic(k,x,m);
}
// Numerator on denominator 2, coordinate 0 = no new prescription.
array<int,4> contraction(int a,int b){
 array<int,4> w{};
 if(!a&&!b){w[0]=2;return w;}
 for(int s=1;s<=3;s++){
  if(a&&b)w[s]=(a!=b&&(a^b)==s);
  else w[s]=s!=(a|b);
 }
 return w;
}
uint64_t bound(int i,int j,int r=-1,int s=-1){
 uint64_t S=0;
 for(auto&d:duals){
  int k=0,x=0,m=0;
  for(int q=0;q<14;q++)if(q!=i&&q!=j&&q!=r&&q!=s)
   if(int v=d[q])k++,x^=v,m|=1<<v;
  auto A=contraction(d[i],d[j]);auto B=s<0?array<int,4>{2,0,0,0}:contraction(d[r],d[s]);
  uint64_t n=0;
  for(int a=0;a<4;a++)if(A[a])for(int b=0;b<4;b++)if(B[b])
   n+=A[a]*B[b]*(basic(k+(a!=0)+(b!=0),x^a^b,m|(a?1<<a:0)|(b?1<<b:0))>>2);
  S+=min(n,basic(d));
 }
 return S;
}
int main(){
 constexpr int p[]={0,2,1,3};
 for(int z=1;z<1024;z++){
  int d[6]={};for(int q=1;q<6;q++)d[q]=(z>>(2*(q-1)))&3;
  F f{};int j=0;
  for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(a||b!=1)f[j++]=p[d[a]^d[b]];
  duals.push_back(f);
 }
 cout<<"denominator "<<Den<<"\n";
 for(int i=0;i<14;i++)for(int j=i+1;j<14;j++){
  cout<<i<<" "<<j<<" "<<-1<<" "<<-1<<" "<<bound(i,j)<<"\n";
  for(int r=i+1;r<14;r++)for(int s=r+1;s<14;s++)if(r!=j&&s!=j)
   cout<<i<<" "<<j<<" "<<r<<" "<<s<<" "<<bound(i,j,r,s)<<"\n";
 }
 return 0;
}
