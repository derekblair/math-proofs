#include <array>
#include <algorithm>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
#include <unordered_set>
#include <cstdlib>
#include <numeric>
using U=uint32_t;
static U bit(int x){return 1u<<x;}
static int pc(U x){return std::popcount(x);}
template<class Fn>void spectra(U Q,int defect,const std::array<U,32>&C,Fn use){
 auto scan=[&](U W){
  if(!W){use(0,0);return;}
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

#include <unordered_map>
using V=std::vector<U>;using D=std::unordered_map<U,V>;
static int chi(int x,int y){return 1-2*(pc(unsigned(x&y))&1);}
int main(int argc,char**argv){
 assert(argc==2);int mode=atoi(argv[1]);assert(mode==2||mode==57);
 const U Q=0x360101c8U;
 std::array<U,32>C{};
 for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(chi(y,x)<0)C[y]|=bit(x);
 int A[32]{};for(int y=0;y<32;y++)for(int x:{0,1,2,2,2,2,4,5,8,16})A[y]+=chi(x,y);
 // Evaluate restrictive quotient characters first, but check all.
 std::vector<int> freq;for(int y=1;y<32;y++)freq.push_back(y);
 std::sort(freq.begin(),freq.end(),[&](int a,int b){return abs(A[a])>abs(A[b]);});
 auto valid=[&](U f,U extra){
  for(int y:freq){
   int u=18-2*pc(f&C[y])+3-2*pc(extra&C[y]);
   if(abs(u)+abs(A[y])>11)return false;
  }
  return true;
 };
 auto norm=[](U z,U f){z&=f;return z&(f&-f)?z^f:z;};
 auto fill=[&](int w,int k,D&d,const std::set<U>* allowed=nullptr){
  spectra(Q,k,C,[&](U f,U n){if(pc(f)==w&&(!allowed||allowed->contains(f)))d[f].push_back(n);});
 };
 D hot,cold;
 uint64_t visited=0,ok=0,pairs=0,match=0;
 if(mode==57){
  fill(15,3,cold);fill(18,3,hot);
  for(auto &[f,V]:cold){
   for(U a=~f;a;a&=a-1)for(U b=a&(a-1);b;b&=b-1)for(U c=b&(b-1);c;c&=c-1){
    U extra=(a&-a)|(b&-b)|(c&-c),g=f|extra;
    auto h=hot.find(g);if(h==hot.end())continue;
    visited++;if(!valid(g,extra))continue;
    ok++;
    std::set<U>S;
    for(size_t i=0;i<V.size();i++)for(size_t j=0;j<=i;j++){S.insert(norm(V[i]^V[j],f));pairs++;}
    const auto&W=h->second;
    for(size_t i=0;i<W.size();i++)for(size_t j=0;j<=i;j++){
     pairs++;if(S.contains(norm(W[i]^W[j]^C[2],f)))match++;
    }
   }
  }
 }else{
  fill(17,1,hot);
  for(auto&[f,v]:hot)assert(v.size()==1);
  // When both high supports are identical, their phases cancel and
  // the weight-16 pair would have difference supported on at most one
  // site after modulation: impossible by the disjoint-target bound.
  // Otherwise the three doubles form a path: high-high, high-low, high-low.
  std::set<U> need;
  std::set<std::array<U,5>> rows;
  for(auto &[f,V]:hot)for(U a=f;a;a&=a-1)for(U b=~f;b;b&=b-1){
   U x=a&-a,y=b&-b,g=f^x^y;if(g<=f||!hot.contains(g))continue;
   U shared=f&g;
   for(U z=shared;z;z&=z-1){
    U h=z&-z,core=shared^h,F=shared|x|y,extra=x|y|h;
    visited++;if(!valid(F,extra))continue;
    ok++;U s=core|x,t=core|y;need.insert(s);need.insert(t);
    rows.insert({f,g,s,t,core});
   }
  }
  fill(16,5,cold,&need);
  for(auto [f,g,s,t,core]:rows){
   if(!cold.contains(s)||!cold.contains(t))continue;
   U z=hot.at(f)[0]^hot.at(g)[0]^C[2];
   std::set<U>S;for(U n:cold.at(s)){pairs++;S.insert(norm(n,core));}
   for(U n:cold.at(t)){pairs++;if(S.contains(norm(n^z,core)))match++;}
  }
 }
 printf("q18 scope %d: matched support layouts %llu, unsigned layouts %llu, sign-pair work %llu, compatible phases %llu\n",
 mode,(unsigned long long)visited,(unsigned long long)ok,(unsigned long long)pairs,(unsigned long long)match);
 assert(!match);
}
