#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using T=array<int,10>;
array<array<int,5>,5> e{};
array<int,10> ep;
vector<T> P;
int rankof(const T& p){
  int seen=0,r=0;
  for(int i=0;i<10;i++){
   r=r*(10-i)+p[i]-popcount((unsigned)(seen&((1<<p[i])-1)));
   seen|=1<<p[i];
  }
  return r;
}
bool matching(int U){
 if(!U)return true;
 int e=countr_zero((unsigned)U);
 U^=1<<e;
 for(int v=U;v;v&=v-1){
  int f=countr_zero((unsigned)v);
  if(!(ep[e]&ep[f])&&matching(U^(1<<f)))return true;
 }
 return false;
}
int main(){
 int c=0;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
  e[i][j]=e[j][i]=c;
  ep[c++]=(1<<i)|(1<<j);
 }
 array<int,5> q{0,1,2,3,4};
 do{
  T p;
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)
   p[e[i][j]]=e[q[i]][q[j]];
  P.push_back(p);
 }while(next_permutation(q.begin(),q.end()));
 vector<uint8_t> seen(3628800);
 int orb=0, ok=0, labeled=0, valid=0, r=0;
 T s; iota(s.begin(),s.end(),0);
 do{
  if(seen[r])continue;
  ++orb; int count=0;
  for(const T& x:P)for(const T& y:P){
   T p;
   for(int i=0;i<10;i++)p[i]=x[s[y[i]]];
   int id=rankof(p);
   if(!seen[id]){seen[id]=1;++count;}
  }
  labeled+=count;
  bool good=true;
  for(int z=0;z<5;z++){
   int U=(1<<10)-1,cover=0;
   for(int i=0;i<5;i++)if(i!=z){int j=s[e[i][z]];U^=1<<j;cover|=ep[j];}
   if(cover!=31||!matching(U)){good=false;break;}
  }
  if(good){++ok;valid+=count;for(auto x:s)cout<<x<<" ";cout<<"\n";}
 }while(++r,next_permutation(s.begin(),s.end()));
 assert(labeled==3628800&&r==labeled);
 cerr<<"all orbits "<<orb<<", viable "<<ok<<", viable labeled "<<valid<<"\n";
}
