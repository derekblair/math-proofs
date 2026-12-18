#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
struct E{array<unsigned,4> m{};unsigned all=0;};
int main(){
 constexpr uint64_t D=3ull<<20;
 constexpr int co[]={0,2,1,3};
 vector<E> rows;
 for(int z=1;z<1024;z++){
  E r;int n=0;int v[6]={};
  for(int i=1;i<6;i++)v[i]=(z>>(2*(i-1)))&3;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(i||j!=1){
   if(int c=co[v[i]^v[j]])r.m[c]|=1u<<n,r.all|=1u<<n;
   n++;
  }
  rows.push_back(r);
 }
 array<uint64_t,15>w{};
 array<int,15> pass{},total{};
 for(unsigned s=0;s<(1u<<14);s++){
  int j=popcount(s);if(j>5)continue;
  struct Cut{array<unsigned,4>query;uint64_t cost;};
  vector<Cut> C;
  for(auto&r:rows){
   int k=popcount(r.all&~s),g=0,x=0;
   for(int c=1;c<4;c++){
    unsigned a=r.m[c]&~s;
    if(a)g++,x^=c*(popcount(a)&1);
   }
   auto b=!k?D:k==1?D/3:(D/3)>>(k-2+(bool(x)||k>=3&&g==1));
   C.push_back({{0,r.m[1]&s,r.m[2]&s,r.m[3]&s},b});
  }
  uint64_t best=UINT64_MAX;
  array<unsigned,4> cond{};
  auto go=[&](auto const&me,unsigned ps)->void{
   if(!ps){
    uint64_t sum=0;
    for(auto&c:C)if(!(c.query[1]&~cond[1])&&!(c.query[2]&~cond[2])&&!(c.query[3]&~cond[3]))sum+=c.cost;
    best=min(best,sum);
    return;
   }
   unsigned a=ps&-ps;
   int m=ps==s?1:3;
   for(int d=1;d<=m;d++){cond[d]|=a;me(me,ps^a);cond[d]^=a;}
  };
  go(go,s);
  ++total[j];pass[j]+=(best<D);w[j]=max(w[j],best);
 }
 cout<<"den "<<D<<"\n";
 for(int i=0;i<=5;i++)cout<<i<<" "<<pass[i]<<"/"<<total[i]<<" max "<<w[i]<<"\n";
}
