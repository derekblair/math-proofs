#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
struct E{array<unsigned,4> m{};unsigned all=0;};
int main(){
 constexpr uint64_t D=3ull<<44;
 constexpr int co[]={0,2,1,3};
 vector<E> rows;
 for(int z=1;z<1024;z++){
  E r;int b=0;int v[6]={};
  for(int i=1;i<6;i++)v[i]=(z>>(2*(i-1)))&3;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(i||j!=1){
   if(int c=co[v[i]^v[j]])r.m[c]|=1u<<b,r.all|=1u<<b;
   b++;
  }
  rows.push_back(r);
 }
 uint64_t num[15]={1};
 for(int i=1;i<15;i++)num[i]=3*num[i-1];
 array<uint64_t,15> worst{};
 array<int,15> pass{},total{};
 for(unsigned s=0;s<(1u<<14);s++){
  uint64_t ans=0;
  for(auto&r:rows){
   int k=popcount(r.all),n=popcount(r.all&s),m=k-n;
   auto form=[&](unsigned mask,int len){
    int g=0,h=0;
    for(int c=1;c<=3;c++){
     unsigned x=r.m[c]&mask;
     if(x)g++,h^=c*(popcount(x)&1);
    }
    if(!len)return D;
    if(len==1)return D/3;
    return (D/3)>>(len-2+(bool(h)||len>=3&&g==1));
   };
   auto a=form(~0u,k),b=form(~s,m);
   uint64_t v=(b>>(3*n))*num[n];
   ans+=min(a,v);
  }
  int n=popcount(s);
  worst[n]=max(worst[n],ans);
  pass[n]+=(ans<D);
  total[n]++;
 }
 cout<<"den "<<D<<"\n";
 for(int i=0;i<15;i++)cout<<i<<" "<<pass[i]<<"/"<<total[i]<<" max "<<worst[i]<<"\n";
}
