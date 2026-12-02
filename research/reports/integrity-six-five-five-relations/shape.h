#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>
using U=uint32_t; using W=uint64_t;
constexpr U bit(int i){return U(1)<<i;}
inline int sz(U v){return __builtin_popcount(v);}
inline int pop(U& v){int j=__builtin_ctz(v);v&=v-1;return j;}
inline int has(U v,int j){return v>>j&1;}
struct Shape{
 std::array<U,5> before{},after{};
 U upper=0,lower=0;
 std::vector<std::pair<U,U>> middle;
 std::vector<std::array<int,32>> automorphisms;
 explicit Shape(std::string s){
  auto add=[&](auto x, auto y){before[y]|=bit(x);after[x]|=bit(y);};
  if(s=="double"){add(0,1);add(2,3);}
  else if(s=="fork"){add(0,2);add(1,2);}
  else if(s=="star"){add(0,1);add(0,2);add(0,3);}
  else if(s=="chain"){add(0,1);add(0,2);add(1,2);}
  else if(s=="fence"){add(0,1);add(0,2);add(3,1);}
  else if(s=="forkedge"){add(0,1);add(0,2);add(3,4);}
  else if(s=="star4"){add(0,1);add(0,2);add(0,3);add(0,4);}
  else if(s=="kfork"){add(0,1);add(0,2);add(0,3);add(1,2);}
  else if(s=="starext"){add(0,1);add(0,2);add(0,3);add(4,1);}
  else if(s=="chainpair"){add(0,1);add(0,2);add(1,2);add(3,4);}
  else if(s=="square"){add(0,1);add(0,2);add(3,1);add(3,2);}
  else if(s=="path5"){add(0,1);add(0,2);add(3,1);add(3,4);}
  else if(s=="s00"){add(0,1);add(0,2);add(0,3);add(0,4);add(1,2);}
  else if(s=="s01"){add(0,1);add(0,2);add(0,3);add(1,2);add(1,3);}
  else if(s=="s02"){add(0,1);add(0,2);add(0,3);add(1,2);add(3,2);}
  else if(s=="s03"){add(0,1);add(0,2);add(0,3);add(1,2);add(4,2);}
  else if(s=="s04"){add(0,1);add(0,2);add(0,3);add(1,2);add(4,3);}
  else if(s=="s05"){add(0,1);add(0,2);add(0,3);add(4,1);add(4,2);}
  else if(s=="s06"){add(0,1);add(0,2);add(0,3);add(0,4);add(1,2);add(1,3);}
  else if(s=="s07"){add(0,1);add(0,2);add(0,3);add(0,4);add(1,2);add(3,2);}
  else if(s=="s08"){add(0,1);add(0,2);add(0,3);add(0,4);add(1,2);add(3,4);}
  else if(s=="s09"){add(0,1);add(0,2);add(0,3);add(1,2);add(1,3);add(2,3);}
  else if(s=="s10"){add(0,1);add(0,2);add(0,3);add(1,2);add(1,3);add(4,2);}
  else if(s=="s11"){add(0,1);add(0,2);add(0,3);add(1,2);add(4,2);add(4,3);}
  else if(s=="s12"){add(0,1);add(0,2);add(0,3);add(4,1);add(4,2);add(4,3);}
  else if(s=="s13"){add(0,1);add(0,2);add(0,3);add(0,4);add(1,2);add(1,3);add(1,4);}
  else if(s=="s14"){add(0,1);add(0,2);add(0,3);add(0,4);add(1,2);add(1,3);add(2,3);}
  else if(s=="s15"){add(0,1);add(0,2);add(0,3);add(0,4);add(1,2);add(1,3);add(4,2);}
  else if(s=="s16"){add(0,1);add(0,2);add(0,3);add(0,4);add(1,2);add(3,2);add(4,2);}
  else if(s=="s17"){add(0,1);add(0,2);add(0,3);add(1,2);add(1,3);add(4,2);add(4,3);}
  else if(s=="s18"){add(0,1);add(0,2);add(0,3);add(0,4);add(1,2);add(1,3);add(1,4);add(2,3);}
  else if(s=="s19"){add(0,1);add(0,2);add(0,3);add(0,4);add(1,2);add(1,3);add(2,3);add(4,3);}
  else if(s=="s20"){add(0,1);add(0,2);add(0,3);add(0,4);add(1,2);add(1,3);add(4,2);add(4,3);}
  else if(s=="s21"){add(0,1);add(0,2);add(0,3);add(1,2);add(1,3);add(4,1);add(4,2);add(4,3);}
  else if(s=="s22"){add(0,1);add(0,2);add(0,3);add(0,4);add(1,2);add(1,3);add(1,4);add(2,3);add(2,4);}
  else if(s=="s23"){add(0,1);add(0,2);add(0,3);add(0,4);add(1,2);add(1,3);add(1,4);add(2,3);add(4,3);}
  else if(s=="s24"){add(0,1);add(0,2);add(0,3);add(0,4);add(1,2);add(1,3);add(1,4);add(2,3);add(2,4);add(3,4);}
  else assert(false);
  for(U x=1;x<32;x++){
   bool isLower=true,isUpper=true;
   for(int j=0;j<5;j++)if(has(x,j)){
    if(after[j]&~x)isLower=false;
    if(before[j]&~x)isUpper=false;
   }
   if(isUpper)upper|=bit(x);
   if(isLower)lower|=bit(x);
  }
  for(U a=upper;a;){int d=pop(a);
   for(U b=lower;b;){int u=pop(b);bool valid=true;
    for(U z=d;z;)if(U(u)&~after[pop(z)])valid=false;
    if(valid)middle.emplace_back(d,u);
   }
  }
  std::array<int,5> p{0,1,2,3,4};
  do{
   bool valid=true;
   for(int i=0;i<5;i++)for(int j=0;j<5;j++)
    if(has(after[i],j)!=has(after[p[i]],p[j]))valid=false;
   if(valid){
    std::array<int,32> row{};
    for(U x=1;x<32;x++)for(U t=x;t;)row[x]|=bit(p[pop(t)]);
    automorphisms.push_back(row);
   }
  }while(std::next_permutation(p.begin(),p.end()));
 }
 std::vector<std::pair<U,U>> chosen(U m) const {
  std::vector<std::pair<U,U>> r;
  while(m){auto k=pop(m);assert(size_t(k)<middle.size());r.push_back(middle[k]);}
  return r;
 }
};
