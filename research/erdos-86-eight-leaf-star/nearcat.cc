#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using U=__uint128_t;
U bit(int j){return U(1)<<j;}
int pop(U a){return popcount(uint64_t(a))+popcount(uint64_t(a>>64));}
array<U,128> balls;
vector<int> code,V,S;
int id,goal,budget;
uint64_t nodes,counts[9];
ofstream out;
bool emit=true;
int lift(int v,int parity){return v|((parity^(popcount(unsigned(v))&1))<<7);}
void dfs(int i,int remain,int p,U odd){
 if(!remain){
   counts[p]++;
   if(emit){
    out<<'['; bool first=true;
    for(auto x:code){out<<(first?"":",")<<lift(x,1);first=false;}
    for(auto x:S)out<<','<<lift(x,0);
    out<<"]\n";
   }
   return;
 }
 nodes++;
 for(int j=i;j+remain<=int(V.size());++j){
   int x=V[j],w=p+pop(odd&balls[x]);
   if(w>budget)continue;
   S.push_back(x);
   dfs(j+1,remain-1,w,odd^balls[x]);
   S.pop_back();
 }
}
int main(int n,char **v){
 if(n!=5)return 2;
 ifstream in(v[1]);int nc,d,k;
 in>>nc>>d;
 goal=stoi(v[2]);budget=stoi(v[3]);if(budget<0||budget>8)return 3;
 emit=(string(v[4])!="-");if(emit)out.open(v[4]);
 for(int x=0;x<128;++x){
   balls[x]=bit(x);
   for(int j=0;j<7;++j)balls[x]|=bit(x^(1<<j));
 }
 for(id=0;id<nc;++id){
  in>>k;code.clear();V.clear(); S.clear(); U occ=0;
  for(int j=0;j<k;++j){
   int x;in>>x;
   if(!in||bool(occ&balls[x]))return 4;
   occ|=balls[x];code.push_back(x);
  }
  vector<int> extras;
  for(int x=0;x<128;x++){
   int pairs=0;
   for(int y:code)if(popcount(unsigned(x^y))<=2)++pairs;
   if(pairs==1&&find(code.begin(),code.end(),x)==code.end())extras.push_back(x);
  }
  fill(begin(counts),end(counts),0);nodes=0;
  for(int extra:extras){
   V.clear();U oc=occ|balls[extra];
   for(int x=0;x<128;x++)if(!(oc&bit(x)))V.push_back(x);
   code.push_back(extra);dfs(0,goal,0,0);code.pop_back();
  }
  cout<<id<<' '<<extras.size()<<' '<<nodes;
  for(int j=0;j<=budget;++j)cout<<' '<<counts[j];
  cout<<endl;
 }
}
