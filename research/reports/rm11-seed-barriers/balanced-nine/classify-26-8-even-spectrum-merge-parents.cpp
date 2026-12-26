#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
using namespace std;
using H=array<int,5>;
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 string s;
 unsigned idx=0,even=0,projective=0,retained=0;
 map<int,int>M,fullM;map<H,int> profiles;
 while(getline(cin,s)){
  if(s.empty()||s[0]!='?')continue;
  int k,n,q;istringstream p(s.substr(1));p>>k>>n>>q;
  assert(k==8&&n==26&&q==2);++idx;
  array<unsigned,8>r{};
  bool ev=true;
  for(unsigned &x:r){
   assert(getline(cin,s));if(s.back()=='\r')s.pop_back();assert(s.size()==26);
   for(char z:s){assert(z=='0'||z=='1');x=2*x+(z=='1');}
   ev&=!(popcount(x)&1);
  }
  assert(getline(cin,s));assert(s[0]=='$');
  int polyMax=0;
  for(size_t b=0;(b=s.find("z^{",b))!=string::npos;b+=3)polyMax=max(polyMax,stoi(s.substr(b+3)));
  fullM[polyMax]++;
  if(!ev)continue;
  ++even;
  array<unsigned,26>pts{};array<bool,256> seen{};bool good=true;
  for(unsigned i=0;i<26;i++){
   for(int j=0;j<8;j++)pts[i]|=((r[j]>>i)&1)<<j;
   good&=pts[i]!=0&&!seen[pts[i]];seen[pts[i]]=true;
  }
  projective+=good;
  array<int,27>C{};
  unsigned w=0;C[0]=1;
  for(unsigned i=1;i<256;i++){w^=r[countr_zero(i)];C[popcount(w)]++;}
  assert(C[0]==1&&C[10]>0&&none_of(C.begin()+1,C.begin()+10,[](int z){return z;}));
  int m=26;while(!C[m])--m;
  assert(polyMax==m);if(good)M[m]++;
  if(m>18)continue;
  ++retained;
  array<int,256>N{};int different=0;
  for(unsigned v:pts){assert(v);different+=N[v]++==0;assert(N[v]<=2);}
  assert(different==25||different==26);
  profiles[{C[10],C[12],C[14],C[16],C[18]}]++;
  cout<<"code "<<idx;for(auto v:pts)cout<<' '<<v;
  cout<<" | "<<C[10]<<','<<C[12]<<','<<C[14]<<','<<C[16]<<','<<C[18]<<'\n';
 }
 assert(idx==563960&&even==idx&&retained==35323&&projective==562848);
 cout<<"records "<<idx<<" even "<<even<<" projective even "<<projective<<" max18 retained "<<retained<<'\n';
 for(auto [m,k]:M)cout<<"projective max "<<m<<" : "<<k<<'\n';
 for(auto [m,k]:fullM)cout<<"published polynomial max "<<m<<" : "<<k<<'\n';
 for(auto [v,k]:profiles){
  cout<<"profile"; for(auto a:v)cout<<' '<<a;cout<<" : "<<k<<'\n';
 }
}
