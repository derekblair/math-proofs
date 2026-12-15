#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int bc(unsigned x){return __builtin_popcount(x);}
int main(){
 int I[5][5]{},X[8][8]{},k=0;
 for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)I[a][b]=I[b][a]=1<<k++;
 k=0;for(int a=0;a<5;a++)for(int b=5;b<8;b++)X[a][b]=X[b][a]=1<<k++;
 vector<pair<unsigned,unsigned>> cycles;
 array<int,8>P{};iota(P.begin(),P.end(),0);
 do{
  if(P[0]||P[1]>=P[7])continue;
  unsigned i=0,x=0;
  for(int j=0;j<8;j++){
   int a=P[j],b=P[(j+1)%8];if(a<5&&b<5)i|=I[a][b];else x|=X[a][b];
  }
  cycles.push_back({i,x});
 }while(next_permutation(P.begin(),P.end()));
 array<long,11>T{},W{};
 for(unsigned H=0;H<1024;H++)if(bc(H)>=7){
  function<bool(unsigned)> pm=[&](unsigned S){
   if(!S)return true;
   int a=__builtin_ctz(S);S&=S-1;
   for(unsigned L=S;L;L&=L-1)if((I[a][__builtin_ctz(L)]&H)&&pm(S^(L&-L)))return true;
   return false;
  };
  bool fc=true;for(int a=0;a<5;a++)if(!pm(31^(1<<a)))fc=false;
  if(!fc)continue;
  vector<unsigned> hit,avoid;
  for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)if(H&I[a][b])
    for(int i=5;i<8;i++)for(int j=i+1;j<8;j++)hit.push_back(X[a][i]|X[a][j]|X[b][i]|X[b][j]);
  for(auto [i,x]:cycles)if((i&H)==i)avoid.push_back(x);
  sort(avoid.begin(),avoid.end());avoid.erase(unique(avoid.begin(),avoid.end()),avoid.end());
  vector<unsigned> min;
  sort(avoid.begin(),avoid.end(),[](unsigned a,unsigned b){return bc(a)<bc(b)||(bc(a)==bc(b)&&a<b);});
  for(unsigned x:avoid)if(none_of(min.begin(),min.end(),[&](unsigned y){return (x&y)==y;}))min.push_back(x);
  array<char,32768>seen{};
  function<bool(unsigned)> go=[&](unsigned M){
   if(seen[M])return false;
   seen[M]=1;
   for(unsigned p:min)if((M&p)==p)return false;
   for(unsigned p:hit)if(!(M&p)){
    for(unsigned Q=p;Q;Q&=Q-1)if(go(M|(Q&-Q)))return true;
    return false;
   }
   return true;
  };
  T[bc(H)]++;
  if(go(0)){W[bc(H)]++;if(W[bc(H)]<6)cout<<"W "<<H<<'\n';}
 }
 assert(T[7]==90&&T[8]==45&&T[9]==10&&T[10]==1);
 for(int t=7;t<=10;t++){assert(W[t]==0);cout<<t<<' '<<T[t]<<' '<<W[t]<<'\n';}
}
