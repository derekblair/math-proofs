#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=__uint128_t;
U bit(int j){return U(1)<<j;}
int pop(U a){return popcount(uint64_t(a))+popcount(uint64_t(a>>64));}
int low(U a){return uint64_t(a)?countr_zero(uint64_t(a)):64+countr_zero(uint64_t(a>>64));}
int lift(int v,int parity){return v|((parity^(popcount(unsigned(v))&1))<<7);}
struct Qu{U m,nb;};
array<U,128> balls, ban;
vector<Qu> tetra;
vector<int> code,S;
uint64_t nodes, count, shapes,which,tqs;
ofstream out;
int aa,bb;
void dfs(U candidates,int remaining,U Q){
 if(pop(candidates)<remaining)return;
 if(!remaining){
  ++shapes;
  out<<'[';
  for(int x:code)out<<lift(x,1)<<',';
  out<<lift(aa,1)<<','<<lift(bb,1)<<',';
  for(U M=Q;M;M&=M-1)out<<lift(low(M),0)<<',';
  for(size_t i=0;i<S.size();++i)out<<lift(S[i],0)<<(i+1==S.size()?"]\n":",");
  return;
 }
 ++nodes;
 for(int n=pop(candidates);n>=remaining;--n){
   int x=low(candidates);candidates&=candidates-1;
   S.push_back(x);dfs(candidates&~ban[x],remaining-1,Q);S.pop_back();
 }
}
int main(int n,char**v){
 if(n!=3)return 2;
 ifstream in(v[1]);int nc,d,k;
 in>>nc>>d;
 out.open(v[2]);
 for(int x=0;x<128;++x){
  balls[x]=bit(x);
  for(int j=0;j<7;++j)balls[x]|=bit(x^(1<<j));
 }
 for(int x=0;x<128;++x)for(int y=0;y<128;++y)
  if(balls[x]&balls[y])ban[x]|=bit(y);
 set<U> Ms;
 for(int x=0;x<128;x++)
  for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)for(int k=j+1;k<8;k++){
   U m=bit(x)|bit((x^(1<<i)^(1<<j))&127)|bit((x^(1<<i)^(1<<k))&127)|bit((x^(1<<j)^(1<<k))&127);
   if(Ms.insert(m).second){
    U b=0;for(U M=m;M;M&=M-1)b|=ban[low(M)];
    tetra.push_back({m,b});
   }
  }
 if(tetra.size()!=1792)return 5;
 for(int id=0;id<nc;++id){
  in>>k;code.clear();S.clear();U occ=0;
  for(int j=0;j<k;++j){int x;in>>x;if(!in||bool(occ&balls[x]))return 4;occ|=balls[x];code.push_back(x);}
  vector<int> extras;
  for(int x=0;x<128;++x){
   if(find(code.begin(),code.end(),x)!=code.end())continue;
   int pairs=0;
   for(int y:code)if(ban[x]&bit(y))++pairs;
   if(pairs<=1)extras.push_back(x);
  }
  nodes=shapes=which=tqs=0;
  for(int a:extras)for(int b:extras)if(a<b){
   int p=pop(occ&balls[a])+pop((occ^balls[a])&balls[b]);
   if(p!=4)continue;
   ++which;
   U C=~(occ|balls[a]|balls[b]);
   aa=a;bb=b;
   for(auto [m,nb]:tetra)if((C&m)==m){++tqs;dfs(C&~nb,8,m);}
  }
  cout<<id<<' '<<extras.size()<<' '<<which<<' '<<tqs<<' '<<nodes<<' '<<shapes<<endl;
 }
}
