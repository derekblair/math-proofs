#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using E=array<int,3>;
#include "strict_pathscan.hpp"
int phase(E e,vector<int> const&C){
 const unsigned n=C.size();
 for(unsigned i=0;i<n;i++){
   int a=C[i],b=C[(i+1)%n];if(a>b)swap(a,b);
   if(a/7==e[0]&&b/7==e[1]&&(a%7+e[2])%7==b%7)return a%7;
 }
 return -1;
}
using U=uint64_t;
constexpr unsigned P=7,M=127;
vector<pair<unsigned,unsigned>> masks;
array<U,49> translate;
unsigned rot(unsigned S,unsigned v){return ((S<<v)|(S>>(7-v)))&127;}
int width(unsigned S){return popcount(S);}
map<U,bool> memo;
bool viable(U R){
 auto it=memo.find(R);
 if(it!=memo.end())return it->second;
 const bool ok=[&](){
  for(auto [A,B]:masks){
   unsigned C=0;
   unsigned remaining = min({6,7-width(A),7-width(B),10-width(A)-width(B)});
   for(U p=R;p;p&=p-1){
    const unsigned j=countr_zero(p), b=j/7,c=j%7;
    // t uncovered by A and B forces deletion of t+c in the third list.
    C|=rot(127^(A|rot(B,(7-b)%7)),c);
    if(unsigned(width(C))>remaining)break;
   }
   if(unsigned(width(C))<=remaining)return true;
  }
  return false;
 }();
 memo.emplace(R,ok);
 return ok;
}
int main(){
 for(unsigned A=0;A<M;A++){
  bool first=true;
  for(unsigned t=1;t<P;t++)if(rot(A,t)<A)first=false;
  if(!first)continue;
  for(unsigned B=0;B<M;B++)
    if(width(A)+width(B)<=7)masks.emplace_back(A,B);
 }
 array<E,3> T;long long count=0,num=0,non=0;
 while(cin>>T[0][0]>>T[0][1]>>T[0][2]){
  for(int j=1;j<3;j++)for(int &q:T[j])cin>>q;
  ++count;
  for(unsigned i=0;i<3;i++)checker.add(T[i],1<<i);
  map<E,vector<int>> rows;
  checker.check(T[0],1,[&](unsigned t,vector<int>const &C){
    if(t==7){
      E r={phase(T[0],C),phase(T[1],C),phase(T[2],C)};
      assert(r[0]==0&&r[1]>=0&&r[2]>=0);
      rows.try_emplace(r,C);
    }
    return false;
  });
  for(int i=2;i>=0;i--)checker.del(T[i]);
  U mask=0;
  if(rows.empty())continue;
  ++non;
  for(auto &[r,C]:rows)mask|=1ull<<(7*r[1]+r[2]);
  if(viable(mask))continue;
  ++num;
  for(auto o:T)cout<<o[0]<<" "<<o[1]<<" "<<o[2]<<" ";
  for(auto &[r,C]:rows){
    cout<<"| "<<r[0]<<" "<<r[1]<<" "<<r[2]<<" "<<C.size()<<" ";
    for(int v:C)cout<<v<<" ";
  }
  cout<<"\n";
 }
 cerr<<"tested "<<count<<" nonempty "<<non<<" hard "<<num<<" memo "<<memo.size()<<"\n";
}
