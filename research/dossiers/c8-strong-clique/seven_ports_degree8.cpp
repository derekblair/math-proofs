#include <algorithm>
#include <array>
#include <cassert>
#include <numeric>
#include <functional>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using A=array<unsigned,7>;
int lo(unsigned x){return __builtin_ctz(x);}
int bc(unsigned x){return __builtin_popcount(x);}
int main(){
 string s;int C;A G;
 array<int,26>T{},W{};
 while(cin>>s){
  if(s!="FC"){getline(cin,s);continue;}
  assert((cin>>C) && 7<=C && C<=19); if(C!=12){getline(cin,s);continue;} for(unsigned &a:G)assert((cin>>a) && a<128);
  A h4{},h5{},h6{};
  for(int x=0;x<7;x++){
   function<void(int,unsigned,int)> go=[&](int y,unsigned Q,int l){
    if(l==4)h4[x]|=1<<y;
    if(l==5)h5[x]|=1<<y;
    if(l==6){h6[x]|=1<<y;return;}
    for(unsigned z=G[y]&Q;z;z&=z-1)go(lo(z),Q^(z&-z),l+1);
   };
   go(x,127^(1u<<x),0);
  }
  auto cross=[&](unsigned a,unsigned b,const A& R){
   for(;a;a&=a-1)if(R[lo(a)]&b)return false;
   return true;
  };
  vector<unsigned>A0;
  for(unsigned a=0;a<128;a++)if(bc(a)<=8 && cross(a,a,h6))A0.push_back(a);
  bool viable=false;
  for(unsigned a:A0){
   int need=8-bc(a);
   if(need<=0){viable=true;break;}
   vector<unsigned>B;
   for(unsigned b:A0){
    unsigned U=127^(a|b);
    if(!cross(U,U,G)||!cross(a,b,h5))continue;
    B.push_back(b);
   }
   vector<unsigned>S;
   function<bool(int)> go=[&](int first){
    if(int(S.size())>=need)return true;
    for(int i=first;i<int(B.size());i++){
     if(!all_of(S.begin(),S.end(),[&](unsigned b){return cross(b,B[i],h4);}))continue;
     S.push_back(B[i]);if(go(i))return true;S.pop_back();
    }
    return false;
   };
   if(go(0)){viable=true;break;}
  }
  T[C]++;W[C]+=viable;
  if(viable&&true){
   cout<<"FC "<<C;for(auto x:G)cout<<' '<<x;cout<<'\n';
  }
 }
 for(int e=12;e<=24;e++)if(T[e])cout<<e<<' '<<T[e]<<' '<<W[e]<<'\n';
}
