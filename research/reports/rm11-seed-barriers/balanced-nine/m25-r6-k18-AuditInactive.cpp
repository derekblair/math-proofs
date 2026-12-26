#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>
using U=uint64_t;
using V=std::array<int,64>;
int s(int n){
 switch(n){case 6:case -2:case -10:case -18:return 1;case -6:case 2:case 10:case 18:return -1;default:return 0;}
}
int chi(int x,int y){return 1-2*(std::popcount(unsigned(x&y))&1);}
int main(int ac,char**av){
 assert(ac==3);int p=atoi(av[1]);assert(p==13||p==15);
 char t[8];assert(scanf("%7s",t)==1);
 V F{},A{};U support=0;
 for(int x=0;x<64;x++){assert(scanf("%d",&F[x])==1);if(F[x])support|=U(1)<<x;}
 for(int &a:A)assert(scanf("%d",&a)==1);
 bool good[64][37]{};
 for(int y=0;y<64;y++){
  int numer=0;for(int x=0;x<64;x++)numer+=F[x]*chi(x,y);
  assert(A[y]==2*numer);
  for(int v=p-18;v<=18-p;v+=2)for(int u=-p;u<=p;u+=2){
   int a=s(A[y]-3*(u+v));good[y][v+18]|=bool(a)&&a==s(-3*(u-v));}
 }
 FILE*f=fopen(av[2],"r");assert(f);
 std::set<V> expect;
 V row{};while(fscanf(f,"%d",&row[0])==1){
  for(int y=1;y<64;y++)assert(fscanf(f,"%d",&row[y])==1);
  assert(expect.insert(row).second);
 }
 auto orig=expect.size();unsigned long long tried=0;
 auto rec=[&](auto self,U remaining,int k,V v)->void{
  if(!k){tried++;for(int y=0;y<64;y++)if(!good[y][v[y]+18])return;
   assert(expect.erase(v)==1);return;}
  while(std::popcount(remaining)>=k){
   int x=std::countr_zero(remaining);remaining&=remaining-1;
   V b=v;for(int y=0;y<64;y++)b[y]+=F[x]*chi(x,y);
   self(self,remaining,k-1,b);
  }
 };
 rec(rec,support,18-p,{});
 assert(expect.empty());
 printf("inactive-audit p=%d support=%d combinations=%llu exact=%zu\n",p,std::popcount(support),tried,orig);
}
