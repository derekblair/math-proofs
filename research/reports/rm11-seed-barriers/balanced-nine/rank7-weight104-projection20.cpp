#include <array>
#include <algorithm>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
using U=uint32_t;
static U bit(int x){return 1u<<x;}
static int pc(U x){return std::popcount(x);}
static int chi(int x,int y){return 1-2*(std::popcount(unsigned(x&y))&1);}
template<class Fn>void spectra(U Q,int defect,const std::array<U,32>&C,Fn use){
 auto scan=[&](U W){
  if(!W)return;
  std::vector<int>X;for(U s=W;s;s&=s-1)X.push_back(std::countr_zero(s));
  U p=0,n=0,ng=0;
  for(int x=0;x<32;x++){
   int w=((pc(W)-2*pc(W&C[x]))%3+3)%3;
   if(w==1)p|=bit(x);
   if(w==2)n|=bit(x);
  }
  for(unsigned i=0;i<(1u<<(X.size()-1));i++){
   if(i){
    int x=X[1+std::countr_zero(i)];U t=bit(x),m=ng&t?~C[x]:C[x],s=~m,z=~(p|n);
    U pp=(z&s)|(n&m),nn=(z&m)|(p&s);p=pp;n=nn;ng^=t;
   }
   U F=p|n;if(!F)continue;
   use(F,n&bit(std::countr_zero(F))?n^F:n);
  }
 };
 for(U base=Q;;base=(base-1)&Q){
  int e=defect-2*(pc(Q)-pc(base));
  if(e>=0){
   auto go=[&](auto&&self,U rem,int n,U s)->void{
    if(!n){scan(s);return;}
    while(pc(rem)>=n){U x=rem&-rem;rem^=x;self(self,rem,n-1,s|x);}
   };
   go(go,~Q,e,base);
  }
  if(!base)break;
 }
}

int main(){
 U J=1;for(int i=0;i<5;i++)J|=bit(1<<i);
 std::array<U,32>C{};for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(chi(y,x)<0)C[y]|=bit(x);
 using Dict=std::map<U,std::set<U>>;
 Dict F1,F4,G2,G5;
 std::set<U> finals;
 spectra(J,1,C,[&](U f,U n){if(pc(f)==20)F1[f].insert(n);});
 spectra(J,2,C,[&](U f,U n){if(pc(f)==19)G2[f].insert(n);});
 std::set<U> allowedF,allowedG;
 for(auto &[f,_]:G2)for(U x=~f;x;x&=x-1)allowedF.insert(f|bit(std::countr_zero(x)));
 for(auto &[f,_]:F1){
  allowedF.insert(f);
  for(U x=f;x;x&=x-1)allowedG.insert(f^bit(std::countr_zero(x)));
 }
 spectra(J,4,C,[&](U f,U n){if(pc(f)==20&&allowedF.contains(f))F4[f].insert(n);});
 spectra(J,5,C,[&](U f,U n){if(pc(f)==19&&allowedG.contains(f))G5[f].insert(n);});
 printf("dict sizes %zu %zu %zu %zu\n",F1.size(),F4.size(),G2.size(),G5.size());fflush(stdout);
 auto cost=[&](U f,U n){
  U v=0;int m=pc(f);
  for(int y=0;y<32;y++)if((m-2*pc(f&(n^C[y])))%3)v|=bit(y);
  return pc(v&~J)+2*pc(J&~v);
 };
 const std::set<U> empty;
 auto find=[&](const Dict&D,U k)->const std::set<U>&{auto i=D.find(k);return i==D.end()?empty:i->second;};
 uint64_t joins=0,hits=0,phys=0;
 auto check=[&](U F,U G,U a,U b,U c,U d){
  hits++;
  // The normalized J-signs include the modulation for whichever slice
  // carries J+omega; assignment across four physical labels is explicit.
  std::array<int,4> idx{0,1,2,3};U S[4]={F,F,G,G},N[4]={a,b,c,d};
  while(true){
   U n[4],s[4];
   for(int i=0;i<4;i++){s[i]=S[idx[i]];n[i]=N[idx[i]]^(i==3?(s[i]&C[31]):0);}
   U combined=(n[0]^n[1]^n[2]^n[3])&G;
   assert(combined==0||combined==G);
   if(combined==G)n[0]^=s[0];
   std::vector<int> locations;
   for(int x=0;x<32;x++)for(int t=0;t<4;t++){
    int v=0;
    for(int i=0;i<4;i++)if(s[i]&bit(x))v+=chi(i,t)*(1-2*int((n[i]>>x)&1));
    if(v%3)locations.push_back((x<<1)|(t&1)|((t&2)<<5));
   }
   assert(locations.size()==21);
   bool keep=true;
   for(int y=1;y<128;y++){
    int a0=0,b0=0;
    for(int z:{0,1,2,4,8,16,32,62,64,65})a0+=chi(y,z);
    for(int z:locations)b0+=chi(y,z);
    if(std::abs(a0)+std::abs(b0)>11){keep=false;break;}
   }
   phys+=keep;
   if(keep){printf("LIVE");for(int z:locations)printf(" %d",z);puts("");}
   if(!std::next_permutation(idx.begin(),idx.end()))break;
  }
 };
 for(U F:allowedF){
  auto&fa=find(F1,F);auto&fb=find(F4,F);
  if(fa.empty()&&fb.empty())continue;
  for(U x=F;x;x&=x-1){
   U z=bit(std::countr_zero(x)),G=F^z;
   auto&ga=find(G2,G);auto&gb=find(G5,G);
   if(ga.empty()&&gb.empty())continue;
   unsigned p0=std::countr_zero(G);U shift=G&C[31];
   auto canon=[&](U n){return (n&bit(p0))?n^G:n;};
   auto test=[&](const auto&L,int l,const auto&M,int m,const auto&N,int n){
    int k=12-l-m-n;
    for(U a:L)for(U b:M)for(U c:N){
     U d=canon(((a^b)&G)^c^shift);joins++;
     if(cost(G,d)<=k)check(F,G,a,b,c,d);
    }
   };
   test(fa,1,fa,1,ga,2);
   test(fa,1,fa,1,gb,5);
   test(fa,1,fb,4,ga,2);
   test(fb,4,fb,4,ga,2);
   for(U a:fa)for(U b:ga)for(U c:ga){
    U f=canon((a&G)^b^c^shift);
    for(U d:{f,f|z}){joins++;if(cost(F,d)<=7)check(F,G,a,d,b,c);}
   }
  }
 }
 printf("joined %llu signed matches %llu unsigned matches %llu\n",
 (unsigned long long)joins,(unsigned long long)hits,(unsigned long long)phys);
}
