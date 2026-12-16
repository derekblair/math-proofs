#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;using H=uint32_t;using M=pair<H,H>;
struct Input{M p;int s;set<M> orbit;};
int support(M a){
 int m=0,t=0;for(H z:{a.first,a.second}){
  for(;z;z&=z-1){int w=countr_zero(z);m|=w|((t^(popcount(unsigned(w))&1))<<5);}++t;
 }
 return m;
}
H place(H z,int odd,const array<int,6>&p){
 H b=0;for(;z;z&=z-1){int w=countr_zero(z),i=w|((odd^(popcount(unsigned(w))&1))<<5),j=0;
  for(int k=0;k<6;k++)if(i>>k&1)j|=1<<p[k];b|=H(1)<<(j&31);
 }
 return b;
}
H lit_sum(H a,H b){H c=0;for(;a;a&=a-1)for(H q=b;q;q&=q-1)c|=H(1)<<(countr_zero(a)^countr_zero(q));return c;}
int main(int argc,char**argv){
 assert(argc==2);ifstream in(argv[1]);vector<Input>T;set<M> labelled[64];
 for(U x;in>>hex>>x;){
  int s,n;assert(in>>dec>>s>>n);
  auto f=M{H(x>>32),H(x)};assert(support(f)==s);
  array<int,6>p{};iota(p.begin(),p.end(),0);set<M> O;
  do{ O.emplace(place(f.first,0,p),place(f.second,1,p)); }while(next_permutation(p.begin(),p.end()));
  assert(O.size()==n);
  for(auto v:O)assert(labelled[support(v)].insert(v).second);
  T.push_back({f,s,move(O)});
 }
 assert(T.size()==33);
 for(int i=0;i<6;i++)assert(labelled[1<<i].contains(M{1,H(1)<<((1<<i)&31)}));
 U joins=0,full=0;int minP=65,minV=65;
 for(int i=0;i<T.size();i++)for(int j=i;j<T.size();j++)for(auto b:T[j].orbit){
  auto a=T[i].p;int s=T[i].s|support(b);++joins;
  auto P=lit_sum(a.second,b.second),V=lit_sum(a.first,b.second)|lit_sum(b.first,a.second);
  bool cov=false;for(auto [p,v]:labelled[s])if(!(p&~P)&&!(v&~V)){cov=true;break;}
  assert(cov);
  if(T[i].s==63&&support(b)==63){++full;minP=min(minP,popcount(P));minV=min(minV,popcount(V));}
 }
 assert(minP==28&&minV==30);
 cout<<"independent exact marginal lower cover: "<<T.size()<<" orbits, "<<joins<<" joins, "<<full<<" full/full, minimum "<<minP<<"/"<<minV<<"\n";
}
