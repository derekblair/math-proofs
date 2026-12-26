#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
int main(){
 for(int rank=4;rank<=9;rank++){
  vector<int>P{0},V;
  for(int i=0;i<rank;i++)P.push_back(1<<i);
  for(int x=1;x<(1<<rank);x++)if(__builtin_popcount(unsigned(x))!=1)V.push_back(x);
  array<int,512>c{};
  for(int i=0;i<int(P.size());i++)for(int j=0;j<i;j++)c[P[i]^P[j]]++;
  map<array<int,5>,uint64_t>A;
  uint64_t visits=0;
  auto go=[&](auto&& self,int at,int left)->void{
   if(!left){
    array<int,5> h{};
    for(auto x:c)if(x){assert(x<=5);h[x-1]++;}
    int sum=0;for(int j=0;j<5;j++)sum+=(j+1)*h[j];assert(sum==55);
    A[h]++;visits++;return;
   }
   for(int i=at;i<=int(V.size())-left;i++){
    int x=V[i];for(int y:P)c[x^y]++;
    P.push_back(x);self(self,i+1,left-1);P.pop_back();
    for(int y:P)c[x^y]--;
   }
  };
  go(go,0,10-rank);
  uint64_t exp=1,j=0;for(int i=10-rank;i>0;i--,j++)exp=exp*(V.size()-j)/(j+1);
  assert(visits==exp);
  cout<<"rank "<<rank<<" presentations "<<visits<<" profiles "<<A.size()<<"\n";
  for(auto [h,num]:A){cout<<"hist "<<rank;for(int v:h)cout<<" "<<v;cout<<" "<<num<<"\n";}
 }
}
