#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using Perm=array<int,64>;
const U full=~U(0);
Perm L,R,tau;
vector<Perm> perms;
template<class H> void each(U f,H h){for(;f;f&=f-1)h(countr_zero(f));}
U image(U f,Perm const&p){U g=0;each(f,[&](int i){g|=U(1)<<p[i];});return g;}
U shift(U f,int j){
 if(j&1)f=((f&0x5555555555555555ull)<<1)|((f>>1)&0x5555555555555555ull);
 if(j&2)f=((f&0x3333333333333333ull)<<2)|((f>>2)&0x3333333333333333ull);
 if(j&4)f=((f&0x0f0f0f0f0f0f0f0full)<<4)|((f>>4)&0x0f0f0f0f0f0f0f0full);
 if(j&8)f=((f&0x00ff00ff00ff00ffull)<<8)|((f>>8)&0x00ff00ff00ff00ffull);
 if(j&16)f=((f&0x0000ffff0000ffffull)<<16)|((f>>16)&0x0000ffff0000ffffull);
 if(j&32)f=(f<<32)|(f>>32);
 return f;
}
int support(U f){
 int S=0;
 each(f,[&](int i){
  unsigned p=i>>3,v=i&7;
  S|=p|v|((popcount(p)%2||(popcount(v)%2==0))?8:0);
 });
 return S;
}
bool pure(U f){
 if(popcount(f)%4)return false;
 for(int d:{1,2,3,4,5,6})if(shift(f,d)==f&&shift(f,d<<3)==f)return true;
 return false;
}
void init(){
 for(int i=0;i<64;i++){int p=i>>3,v=i&7;L[i]=v*8+p;R[i]=v*8+(p^v);tau[i]=p*8+(p^v);}
 array<int,4> a{0,1,2,3};
 do{
  Perm p;
  for(int i=0;i<64;i++){
   unsigned h=i>>3,l=i&7;
   h|=(popcount(h)%2)<<3;l|=(1^(popcount(l)%2))<<3;
   int H=0,V=0;for(int j=0;j<4;j++){H|=(h>>j&1)<<a[j];V|=(l>>j&1)<<a[j];}
   p[i]=(H&7)*8+(V&7);
  }
  perms.push_back(p);
 }while(next_permutation(a.begin(),a.end()));
}
struct Raw{U f;array<U,64> trans;};
Raw entry(U f){
 Raw r{f,{}};U p=image(f,R);
 for(int i=0;i<64;i++)r.trans[i]=shift(p,i);
 return r;
}
struct State{U f,left;int S;vector<Raw> orbit;};
vector<State> states;
unordered_map<U,int> idx;
int add(U f){
 if(auto i=idx.find(f);i!=idx.end())return i->second;
 if(popcount(f)>25){idx.emplace(f,-1);return -1;}
 vector<U> orbit;for(auto const&p:perms)orbit.push_back(image(f,p));
 sort(orbit.begin(),orbit.end());orbit.erase(unique(orbit.begin(),orbit.end()),orbit.end());
 U c=orbit.front();int j=states.size();State s{c,image(c,L),support(c),{}};
 for(U v:orbit){idx.emplace(v,j);s.orbit.push_back(entry(v));}
 states.push_back(move(s));
 return j;
}
U join(U left,Raw const&right){
 U s=0;each(left,[&](int x){s|=right.trans[x];});
 return s|image(s,tau);
}

int dirty(U f){
 int s=0;each(f,[&](int x){
  int p=x>>3,v=x&7;p|=(popcount(unsigned(p))&1)<<3;v|=(1^(popcount(unsigned(v))&1))<<3;
  s|=15^(p|v);
 });return s;
}
int main(){
 init();for(int i=0;i<4;i++)add(1ULL<<((1<<i)&7));
 uint64_t tries=0;
 for(int i=0;i<states.size();i++){
  U f=states[i].left;
  for(int j=0;j<=i;j++){
   auto O=states[j].orbit;
   for(auto&d:O){add(join(f,d));++tries;}
  }
 }
 int best=64,count=0,bestK=0;
 for(auto&r:states)if(r.S==15&&popcount(unsigned(dirty(r.f)))>=3){
  ++count;cout<<"POINT "<<hex<<r.f<<dec<<" WIDTH "<<popcount(r.f)<<" DIRTY "<<dirty(r.f)<<" PURE "<<pure(r.f)<<endl;
  int w=popcount(r.f);
  if(w<best){best=w;bestK=pure(r.f);}
 }
 cout<<"unrestricted projected support4 width<=25 exact orbits "<<states.size()<<" transitions "<<tries<<"; three or more dirty "<<count<<" min "<<best<<" periodic "<<bestK<<endl;
}
