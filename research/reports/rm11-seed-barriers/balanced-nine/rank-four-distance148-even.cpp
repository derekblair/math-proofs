#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
int q(int a){return ((a&1)&&(a&2))^((a&4)&&(a&8))^((a>>2)&1)^((a>>3)&1);}
int pc(int a){return popcount(unsigned(a))&1;}
template<size_t N> void W(array<int,N>&f){
 for(size_t k=1;k<N;k*=2)for(size_t i=0;i<N;i++)if(!(i&k)){
  int a=f[i],b=f[i|k];f[i]=a+b;f[i|k]=a-b;
 }
}
array<int,2048> typ;
vector<int> mon;
int truth(int P,int a){
 int c=0;for(int i=0;i<(int)mon.size();i++)if((a&mon[i])==mon[i])c^=(P>>i)&1;
 return c;
}
vector<int> span(const vector<int>&b){
 vector<int> s{0};
 for(int a:b){int n=s.size();for(int i=0;i<n;i++)s.push_back(s[i]^a);}
 return s;
}
vector<vector<int>> bases(int n,int d){
 vector<vector<int>> out;
 for(int p=0;p<(1<<n);p++)if(popcount(unsigned(p))==d){
  vector<int> b;vector<pair<int,int>> free;
  for(int i=0;i<n;i++)if(p>>i&1){
    for(int j=i+1;j<n;j++)if(!(p>>j&1))free.emplace_back(b.size(),j);
    b.push_back(1<<i);
  }
  for(int m=0;m<(1<<(int)free.size());m++){
   auto old=b;
   for(int j=0;j<(int)free.size();j++)if(m>>j&1)b[free[j].first]|=1<<free[j].second;
   out.push_back(b);b=old;
  }
 }
 return out;
}
long long full[3]{},quart[3]{},good[3]{},sol[3]{};
int fixedQ;
void verify(int r,vector<int>b){
 assert(b.size()==4);
 auto S=span(b);
 array<int,256> v{};
 for(int z=0;z<16;z++){
  array<int,16> s{};
  for(int a=0;a<16;a++)s[a]=1-2*(q(a)^truth(S[z],a));
  W(s);
  for(int x=0;x<16;x++){
    int h=(s[x]%3+4)%3-1;
    v[x+16*z]=z?h:-h;
  }
 }
 assert(count_if(v.begin(),v.end(),[](int x){return x!=0;})==148);
 auto f=v;W(f);
 if(good[r]%4096==1){
  for(int a=0;a<256;a++){
   int g=0;
   for(int x=0;x<256;x++)g+=(1-2*pc(a&x))*v[x];
   assert(g==f[a]);
  }
 }
 for(int j=0;j<16;j++)for(int a=0;a<16;a++){
  const int y=(1-2*q(a))*f[a+16*j];
  if(y!=-14&&y!=-6&&y!=2&&y!=10)return;
 }
 ++sol[r];
 cout<<"v half candidate "<<r;
 for(int i:b)cout<<' '<<i;
 cout<<'\n';
}
int main(){
 for(int d:{2,3,4})for(int m=1;m<16;m++)if(popcount(unsigned(m))==d)mon.push_back(m);
 assert(mon.size()==11);
 fixedQ=(1<<0)|(1<<5); // monomials 3 and 12 in increasing order.
 assert(mon[0]==3 && mon[5]==12);
 for(int P=0;P<2048;P++){
  array<int,16> f{};
  for(int a=0;a<16;a++)f[a]=1-2*truth(P,a);
  W(f);
  for(int &x:f)x=(x%3+4)%3-1;
  int w=count_if(f.begin(),f.end(),[](int n){return n!=0;});
  W(f);
  if(all_of(f.begin(),f.end(),[](int n){return abs(n)==2||abs(n)==4;})){
   assert(P<1024);
   assert((w==10)==(P>=64));
   typ[P]=w;
  }
 }
 assert(count(typ.begin(),typ.end(),4)==35&&count(typ.begin(),typ.end(),10)==840&&count(typ.begin(),typ.end(),16)==28);
 for(int r=0;r<=2;r++){
  auto P=bases(4,r);
  for(const auto&B:bases(6,4-r)){
   auto T=span(B);
   int a4=0,a16=0;
   for(int x:T){a4+=typ[fixedQ^x]==4;a16+=typ[fixedQ^x]==16;}
   if(a4!=(18-(16-(1<<(4-r))))/2||a4+a16!=(int)T.size())continue;
   quart[r]++;
   vector<int> cosets;
   for(int x=0;x<64;x++)if(none_of(T.begin(),T.end(),[&](int w){return (x^w)<x;}))cosets.push_back(x);
   for(auto C:P){
    vector<int>b=B;
    auto rec=[&](auto&&self)->void{
     int d=b.size()-B.size();
     if(d==r){++good[r];verify(r,b);return;}
     for(int x:cosets){
      ++full[r];
      int c=(C[d]<<6)|x;
      auto S=span(b);
      if(any_of(S.begin(),S.end(),[&](int u){return typ[fixedQ^c^u]!=10;}))continue;
      b.push_back(c);self(self);b.pop_back();
     }
    };
    rec(rec);
   }
  }
  assert(sol[r]==0 && good[r]==(r==2?193840:0) && quart[r]==(r==2?110:0) && full[r]==(r==2?635040:0));
  cout<<"rank "<<r<<" quad "<<quart[r]<<" branch "<<full[r]<<" local "<<good[r]<<" V "<<sol[r]<<'\n';
 }
}
