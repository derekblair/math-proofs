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
using W=array<int,64>;
int chi(int a,int x){return 1-2*(popcount(unsigned(a&x))&1);}
struct Form{uint64_t q,dual;};
int main(){
 array<unsigned,64> pairmask{};
 for(int x=0;x<64;x++){
  int k=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,k++)
   if((x>>i&1)&&(x>>j&1))pairmask[x]|=1u<<k;
 }
 vector<Form> forms;
 for(unsigned u=0;u<(1u<<15);u++){
  array<int,6> g{};int k=0;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,k++)if(u>>k&1){g[i]|=1u<<j;g[j]|=1u<<i;}
  uint64_t seen=0,q=0,dual=0;
  for(int b=0;b<64;b++){
   int a=0;for(int i=0;i<6;i++)a|=(popcount(unsigned(b&g[i]))&1)<<i;
   seen|=1ull<<a;
   if(popcount(pairmask[b]&u)&1){q|=1ull<<b;dual|=1ull<<a;}
  }
  if(seen!=~0ull)continue;
  if(popcount(q)>32)dual=~dual;
  forms.push_back({q,dual});
 }
 assert(forms.size()==13888);
 vector<int>B{0,1,2,4,8,16,32},D;
 W a{};
 for(int x=0;x<64;x++){
  if(find(B.begin(),B.end(),x)==B.end())D.push_back(x);
  else for(int j=0;j<64;j++)a[j]+=chi(j,x);
 }
 set<W> roots;
 long long n21=0,n24=0,forms_checked=0,positive=0;
 function<void(int,int,uint64_t,uint64_t)> rec=[&](int i,int d,uint64_t s,uint64_t sign){
  if(d==5){
   int nz=0;for(int j=0;j<64;j++)nz+=a[j]%3!=0;
   if(nz>24)return;
   assert(nz==21||nz==24);
   (nz==21?n21:n24)++;
   for(auto [q,e]:forms)if((q&s)==sign){
    forms_checked++;
    W means{};bool ok=true;
    for(int j=0;j<64;j++){
     means[j]=-8+((e>>j&1)?-a[j]:a[j]);
     if(means[j]<-14){ok=false;break;}
    }
    if(ok){positive++;roots.insert(means);}
   }
   return;
  }
  for(;i<=(int)D.size()-(5-d);i++){
   const int x=D[i];
   for(int j=0;j<64;j++)a[j]+=chi(j,x);
   rec(i+1,d+1,s|(1ull<<x),sign);
   for(int j=0;j<64;j++)a[j]-=2*chi(j,x);
   rec(i+1,d+1,s|(1ull<<x),sign|(1ull<<x));
   for(int j=0;j<64;j++)a[j]+=chi(j,x);
  }
 };
 rec(0,0,0,0);
 assert(n21==56&&n24==1435&&forms_checked==598080&&positive==487200&&roots.size()==170660);
 cerr<<n21<<" "<<n24<<" forms "<<forms_checked<<" compatible "<<positive<<" distinct means "<<roots.size()<<endl;
 map<pair<int,int>,long long> freq;
 for(auto obj:roots){
  int nz=0;for(int y:obj)nz+=(y+8)%3!=0;
  freq[{nz,count(obj.begin(),obj.end(),-14)}]++;
  for(int y:obj)cout<<y<<' ';cout<<'\n';
 }
 for(auto [p,n]:freq)cerr<<p.first<<" "<<p.second<<" "<<n<<'\n';
}
