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
#include "affine_pathscan.hpp"
int phase(E e,vector<int> const&C){
 const unsigned n=C.size();
 for(unsigned i=0;i<n;i++){
   int a=C[i],b=C[(i+1)%n];if(a>b)swap(a,b);
   if(a/7==e[0]&&b/7==e[1]&&(a%7+e[2])%7==b%7)return a%7;
 }
 return -1;
}
bool full(array<E,3> v){
 array<int,7> P{};
 array<int,3> j={0,1,2};
 do{
  int e=0,s=0;
  for(int a=0;a<3;a++){
   e+=v[a][j[a]];
   for(int b=a+1;b<3;b++)s+=j[a]>j[b];
  }
  P[e%7]+=(s%2)?-1:1;
 }while(next_permutation(j.begin(),j.end()));
 return any_of(P.begin(),P.end(),[](int z){return z;});
}
int main(){
 array<E,3> T;
 long long count=0,maxp=0,num=0;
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
  maxp=max(maxp,(long long)rows.size());
  bool found=false;
  for(int y=1;y<7&&!found;y++)for(int h=0;h<7&&!found;h++){
   bool ok=true;
   for(int x=0;x<7;x++)if(!rows.contains(E{0,x,(y*x+h)%7})){ok=false;break;}
   if(!ok||y==1)continue;
   ++num;found=true;
   for(auto o:T)cout<<o[0]<<" "<<o[1]<<" "<<o[2]<<" ";
   cout<<"| "<<y<<" "<<h<<" ";
   for(int x=0;x<7;x++){
    E q={0,x,(y*x+h)%7};
    auto const&C=rows.at(q);
    cout<<"| "<<q[0]<<" "<<q[1]<<" "<<q[2]<<" "<<C.size()<<" ";
    for(int v:C)cout<<v<<" ";
   }
   cout<<"\n";
  }

 }
 cerr<<"tested "<<count<<" triplets; max "<<maxp<<" relative phase words; full affine lines "<<num<<"\n";
}
