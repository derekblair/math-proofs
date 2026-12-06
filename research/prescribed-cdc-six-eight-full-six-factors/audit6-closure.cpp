#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using H=uint32_t;
struct S{
 vector<int> p,v;int supp=0;
 S(U f){for(int j=0;j<32;j++){
  if(f>>(j+32)&1){p.push_back(j); supp|=j|((__builtin_popcount(j)&1)<<5);}
  if(f>>j&1){v.push_back(j); supp|=j|((1^(__builtin_popcount(j)&1))<<5);}
 }}
};
H sum(const vector<int>&a,const vector<int>&b){H z=0;for(int i:a)for(int j:b)z|=H(1)<<(i^j);return z;}
int relocate(int x,int t,const array<int,6>&p){
 x|=(t^(__builtin_popcount(x)&1))<<5;
 int v=0;for(int i=0;i<6;i++)if(x>>i&1)v|=1<<p[i];return v&31;
}
int main(){
 map<U,vector<U>> o;map<U,S> records;ifstream in("labelled.txt");U x,y;
 while(in>>hex>>x>>y){
  if(!records.emplace(y,S(y)).second)return 2;
  o[x].push_back(y);
 }
 for(int j=0;j<6;j++)if(!records.contains((1ULL<<32)|(1ULL<<((1<<j)&31))))return 3;
 for(const auto& [x, V]:o){
  const auto& s=records.at(x);
  array<int,6> p{0,1,2,3,4,5};set<U> image;
  do{
   U v=0;for(int i:s.p)v|=1ULL<<(32+relocate(i,0,p));for(int i:s.v)v|=1ULL<<relocate(i,1,p);image.insert(v);
  }while(next_permutation(p.begin(),p.end()));
  if(image!=set<U>(V.begin(),V.end())||*image.begin()!=x)return 4;
  if(s.p.empty()||s.v.empty()||s.p.size()>10||s.v.size()>10)return 5;
 }
 uint64_t tries=0,kept=0;
 for(auto i=o.begin();i!=o.end();++i)for(auto j=i;j!=o.end();++j){
  auto const& a=records.at(i->first);
  for(U y:j->second){
   auto const& b=records.at(y);++tries;
   H v=sum(a.p,b.v)|sum(b.p,a.v);
   if(__builtin_popcount(v)>10)continue;
   if((a.supp|b.supp)==63)return 6;
   H p=sum(a.v,b.v);
   if(__builtin_popcount(p)>10)continue;
   if(!records.contains((U(p)<<32)|v))return 7;++kept;
  }
 }
 cout<<"independent direct-point six-support certificate: "<<o.size()<<" orbits, "<<records.size()<<" labelled, "<<tries<<" joins, "<<kept<<" allowed; no full-support root of width <=10\n";
}
