#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Row=array<int,16>;
int chi(int a,int b){return 1-2*(popcount(unsigned(a&b))%2);}
int afrank(vector<int> S){
 int r=0;array<int,4>B{};
 for(int a:S){a^=S[0];while(a){int b=bit_width(unsigned(a))-1;if(!B[b]){B[b]=a;++r;break;}a^=B[b];}}
 return r;
}
int main(){
 const set<int> S{0,1,2,4,8,15};
 vector<int> T,base,free;
 for(int i=0;i<16;i++)if(!S.contains(i))T.push_back(i);
 for(int i:T){auto H=base;H.push_back(i);if(base.empty()||afrank(H)==int(base.size()))base=H;else free.push_back(i);}
 assert(base.size()==5&&free.size()==5);
 vector<Row> P;
 for(int m=0;m<(1<<free.size());m++){
  Row w{};for(int a=0;a<16;a++){
   for(int x:base)w[a]+=chi(a,x);
   for(int j=0;j<int(free.size());j++)w[a]+=chi(a,free[j])*(1-2*((m>>j)&1));
  }
  P.push_back(w);
 }
 for(int wt:{26,32,38,44}){
  int k=(wt-22)/2;unsigned long long tests=0;
  map<pair<int,int>,unsigned long long> out;
  vector<int>C;
  function<void(int)> f=[&](int lo){
   if(int(C.size())!=k){
    for(int j=lo;j<=16-k+int(C.size());j++){C.push_back(j);f(j+1);C.pop_back();}
    return;
   }
   for(int m=0;m<(1<<(k-1));m++){
    Row Q{};for(int a=0;a<16;a++){
     Q[a]=2*chi(a,C[0]);
     for(int j=1;j<k;j++)Q[a]+=2*chi(a,C[j])*(1-2*((m>>(j-1))&1));
    }
    for(auto &w:P){
     ++tests;array<int,4>N{};
     bool good=true;
     for(int a=0;a<16&&good;a++)for(int v:{abs(w[a]+Q[a]),abs(w[a]-Q[a])}){
      if(v>12||v%4){good=false;break;}
      N[v/4]++;
     }
     if(good&&N[0]+N[3]==8)out[{N[2],N[3]}]++;
    }
   }
  };
  f(0);
  const map<int,map<pair<int,int>,unsigned long long>> results{
     {26,{{{4,0},1200}}},{32,{{{9,1},225600}}},
     {38,{{{8,4},1652400},{{14,2},467040}}},{44,{{{13,5},524160}}}};
  assert(out==results.at(wt));
  cout<<wt<<' '<<tests<<':';
  for(auto [bc,n]:out)cout<<' '<<bc.first<<','<<bc.second<<'='<<n;
  cout<<endl;
 }
}
