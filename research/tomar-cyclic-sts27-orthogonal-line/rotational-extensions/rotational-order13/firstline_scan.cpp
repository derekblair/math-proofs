#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <cstdint>
#include <algorithm>
using namespace std;
using W=__uint128_t;
using I=uint32_t;
const W FULL=(W(1)<<117)-1;
const I ALL=(1u<<27)-1;
W b(int i){return W(1)<<i;}
int lo(W x){return uint64_t(x)?countr_zero(uint64_t(x)):64+countr_zero(uint64_t(x>>64));}
int pop(W x){return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
int sh(int m){return ((m<<1)&8191)|(m>>12);}
bool least(int m){for(int t=sh(m);t!=m;t=sh(t))if(t<m)return false;return true;}
struct Obj{
 W allow[27]={},bad[117]={},rc[13]={};
 I ps[117];vector<W> T[8192];
 vector<W> ans;uint64_t nPC=0,steps=0;
 void dfs(I free,W candidate,W z,int R){
  ++steps;
  if(!free){++nPC;
   if(popcount((I)R)==9&&least(8191^R))T[8191^R].push_back(z);
   return;
  }
  int min=999;W ops=0;
  for(I t=free;t;t&=t-1){
   W option=allow[countr_zero(t)]&candidate;
   int a=pop(option);if(a<min){min=a;ops=option;if(a<=1)break;}
  }
  for(W v=ops;v;v&=v-1){
   int i=lo(v);dfs(free^ps[i],candidate&~bad[i],z|b(i),R|(1<<(i/9)));
  }
 }
 bool factor(W remaining,const vector<W>&V){
  if(!remaining)return true;
  size_t n=99999;vector<W> opts;
  for(W t=remaining;t;t&=t-1){
   int k=lo(t); vector<W> row;
   for(W s:V)if((s&b(k))&&(s&remaining)==s){row.push_back(s);if(row.size()>=n)break;}
   if(row.size()<n){n=row.size();opts=move(row);if(n<=1)break;}
  }
  for(W s:opts){
   ans.push_back(s);if(factor(remaining^s,V))return true;ans.pop_back();
  }
  return false;
 }
 int cc(int m){
  I e[27]={};for(int k=0;k<117;k++)if(m>>(k/9)&1)for(I t=ps[k];t;t&=t-1)e[countr_zero(t)]|=ps[k];
  int n=0;for(I t=1,old=0;old!=t;){old=t;for(I q=t;q;q&=q-1)t|=e[countr_zero(q)];n=popcount(t);}
  return n;
 }
};
int main(int argc,char**argv){
 for(int k=1;k<argc;k++){
  Obj O;ifstream in(argv[k]);assert(in.good());
  for(int i=0;i<117;i++){
   int x,y,z;in>>x>>y>>z;assert(x<y&&y<z&&z<27);
   O.ps[i]=(1u<<x)|(1u<<y)|(1u<<z);
   O.allow[x]|=b(i);O.allow[y]|=b(i);O.allow[z]|=b(i);O.rc[i/9]|=b(i);
  }
  for(int i=0;i<117;i++)for(int j=0;j<117;j++)if(O.ps[i]&O.ps[j])O.bad[i]|=b(j);
  O.dfs(ALL,FULL,0,0);
  int non=0,large=0,pass=0,yes=0, mx=0;
  for(int m=0;m<8192;m++)if(least(m)&&popcount((I)m)==4){
   const auto& R=O.T[m];
   if(R.empty())continue;++non;mx=max(mx,(int)R.size());
   if(R.size()<9)continue;++large;
   W want=FULL,got=0;for(int j=0;j<13;j++)if(m>>j&1)want^=O.rc[j];
   for(W v:R)got|=v;
   if(got!=want){cout<<argv[k]<<" BLOCKED "<<m<<" "<<R.size()<<" "<<lo(want&~got)<<" "<<pop(want&~got)<<endl;continue;}
   ++pass;O.ans.clear();
   if(!O.factor(want,R)){cout<<argv[k]<<" COVER_NO_FACTOR "<<m<<" "<<R.size()<<endl;continue;}
   ++yes;cout<<argv[k]<<" POSITIVE "<<m<<" "<<R.size()<<" component0 "<<O.cc(m)<<endl;
   for(auto v:O.ans){cout<<"ROW";for(auto t=v;t;t&=t-1)cout<<" "<<lo(t);cout<<endl;}
  }
  cout<<argv[k]<<" result "<<O.nPC<<" "<<non<<" "<<large<<" "<<pass<<" "<<yes<<" "<<mx<<" "<<O.steps<<endl;
 }
}
