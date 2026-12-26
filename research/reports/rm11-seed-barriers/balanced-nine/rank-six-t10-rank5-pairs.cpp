#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using R=array<int,32>;
using F=array<int,4>;
using P=array<uint8_t,32>;
using Root=array<pair<int,int>,32>;
using U=uint64_t;
template<size_t n>void fw(array<int,n>& a){for(unsigned b=1;b<n;b*=2)for(unsigned x=0;x<n;x++)if(!(x&b)){
 int l=a[x],r=a[x^b];a[x]=l+r;a[x^b]=l-r;
}}
int main(){
 map<int,set<int>> menu;
 for(int s=0;s<256;s++){
  F v{};int k=0,m=0;
  for(int j=0;j<4;j++){int z=s>>(2*j)&3;v[j]=8*z-14;k+=v[j];m+=z==1||z==2;}
  assert(k%4==0);int y=k/4;
  if(m!=int((y+8)%3!=0))continue;
  fw(v);
  for(int j=1;j<4;j++){assert(v[j]%8==0);menu[y].insert(abs(v[j])/4);}
 }
 assert((menu[-8]==set<int>{6}));
 map<pair<int,int>,array<unsigned,13>> allowed;
 for(auto& [x,a]:menu)for(auto& [y,b]:menu){
  auto &R=allowed[{x,y}];
  for(int u:a)for(int v:b){
   int F=(u+v)/2,G=abs(u-v)/2;
   assert((u+v)%2==0&&F<=12);
   R[F]|=1u<<G;R[G]|=1u<<F;
  }
 }
 map<unsigned,set<Root>> banks;
 int rows=0;
 Root Y{};
 while(cin>>Y[0].first){
  for(int i=0;i<64;i++)if(i)cin>>(i%2?Y[i/2].second:Y[i/2].first);
  rows++;
  unsigned om=0;
  for(int j=0;j<32;j++){
   auto& [a,b]=Y[j];if(a>b)swap(a,b);
   assert((a-b)%4==0);
   assert(((a+8)%3!=0)==((b+8)%3!=0));
   if((a+8)%3)om|=1u<<j;
  }
  banks[om].insert(Y);
 }
 uint64_t tests=0,roots=0,together=0,joins=0;
 for(auto&[mask,forms]:banks){
  vector<int> H,Z;
  for(int i=0;i<32;i++)if(mask>>i&1)H.push_back(i);else Z.push_back(i);
  set<P> cloud;
  R W{};
  function<void(size_t)> f=[&](size_t i){
   if(i<H.size()){
    for(int d:{0,1,-1}){W[H[i]]=d;f(i+1);}
    return;
   }
   tests++;
   R V=W;fw(V);for(int& a:V)a=(a+64)%3-1;
   fw(V);P p{};
   for(int j=0;j<32;j++){int v=abs(V[j]);if(v>12||(v%2))return;p[j]=v;}
   for(int j:Z)if(p[j]%3)return;
   cloud.insert(p);
  };
  f(0);
  vector<P> V(cloud.begin(),cloud.end());
  const size_t n=(V.size()+63)/64;
  array<array<vector<U>,13>,32> bits{};
  for(auto &t:bits)for(auto &a:t)a.resize(n);
  for(size_t i=0;i<V.size();i++)for(int x=0;x<32;x++)bits[x][V[i][x]][i/64]|=1ull<<(i%64);
  uint64_t possible=0;
  for(auto& Y:forms){
   roots++;
   array<const array<unsigned,13>*,32> A{};
   for(int x=0;x<32;x++)A[x]=&allowed[Y[x]];
   vector<U> good(n,~0ull);
   bool any=true;
   for(int x=0;x<32&&any;x++){
    unsigned sup=0;for(int j=0;j<=12;j++)if((*A[x])[j]&0x1555u)sup|=1u<<j;
    any=false;
    for(size_t i=0;i<n;i++)if(good[i]){
     U Q=0;for(unsigned m=sup;m;m&=m-1)Q|=bits[x][countr_zero(m)][i];
     good[i]&=Q;any|=good[i]!=0;
    }
   }
   if(!any)continue;
   possible++;
   vector<size_t> ids;
   for(size_t i=0;i<n;i++)for(U u=good[i];u;u&=u-1)ids.push_back(i*64+countr_zero(u));
   for(auto i:ids){
    for(size_t j=0;j<n;j++)if(good[j]){
     U Q=good[j];
     for(int x=0;x<32&&Q;x++){
      unsigned sup=(*A[x])[V[i][x]];
      U R=0; for(unsigned m=sup;m;m&=m-1)R|=bits[x][countr_zero(m)][j];
      Q&=R;
     }
     if(Q){joins++;goto matched;}
    }
   }
   continue;
   matched:together++;
  }
  cerr<<"mask "<<mask<<" forms "<<forms.size()<<" slices "<<V.size()<<" local-pass "<<possible<<" cumulative joins "<<together<<endl;
 }
 assert(rows==243&&roots==125&&banks.size()==68&&tests==12045996&&together==0);
 cout<<"raw "<<rows<<" normalized "<<roots<<" masks "<<banks.size()<<" tests "<<tests<<" matched "<<together<<endl;
}
