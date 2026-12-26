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
using D=std::unordered_map<U,std::vector<U>>;
static int chi(int x,int y){return 1-2*(pc(unsigned(x&y))&1);}
int main(int argc,char**argv){
 assert(argc==2);int scope=atoi(argv[1]);assert(scope==42||scope==48||scope==49||scope==50);
 const U Q=0x360101c8U;
 U shift=0;for(U z=Q;z;z&=z-1)shift|=bit(std::countr_zero(z)^2);
 assert(!(Q&shift));
 std::array<U,32>C{};
 for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(chi(y,x)<0)C[y]|=bit(x);
 int A[32]{};for(int y=0;y<32;y++)for(int x:{0,1,2,2,2,2,4,5,8,16})A[y]+=chi(x,y);
 auto valid=[&](U F,U extra,bool triple){
  for(int y=1;y<32;y++){
   int u=19-2*pc(F&C[y])+(triple?2:1)*(pc(extra)-2*pc(extra&C[y]));
   if(abs(u)+abs(A[y])>11)return false;
  }
  return true;
 };
 auto defect=[&](U f,U signs){
  U s=0;int w=pc(f);
  for(int y=0;y<32;y++)if((w-2*pc(f&(signs^C[y])))%3)s|=bit(y);
  return pc(s&~Q)+2*pc(Q&~s);
 };
 auto norm=[](U z,U f){z&=f;return z&(f&-f)?z^f:z;};
 auto fill=[&](int w,int k,D&d,const std::set<U>* allowed=nullptr){
  spectra(Q,k,C,[&](U f,U n){if(pc(f)==w&&(!allowed||allowed->contains(f)))d[f].push_back(n);});
 };
 uint64_t trial=0,phases=0,match=0;
 std::set<std::pair<U,U>>possible;
 std::set<U> target;
 if(scope==42){
  D lo,hi;
  fill(17,1,lo);
  for(auto &[f,ns]:lo)assert(ns.size()==1);
  std::vector<int> dirs;
  for(int y=1;y<32;y++){
   for(int b=0;b<2;b++){
    int overlap=pc((Q|shift)&(b?C[y]:~C[y]));
    if(34-2*overlap<=10){dirs.push_back(y);break;}
   }
  }
  assert((dirs==std::vector<int>{24,25,28,29}));
  for(auto &[f,ns]:lo)for(int y:dirs)for(int x=0;x<32;x++){
   int t=x^y;if(x>=t||f&(bit(x)|bit(t)))continue;
   U ext=bit(x)|bit(t),g=f|ext;
   trial++;
   if(valid(g,ext,false)){possible.insert({g,f});target.insert(g);}
  }
  fill(19,5,hi,&target);
  for(auto [g,f]:possible){
   auto j=hi.find(g);if(j==hi.end())continue;
   const auto &L=j->second;
   for(U n:L){
    U ext=g^f;
    U sign=norm(n^C[2],f);
    for(U e=ext;;e=(e-1)&ext){
     phases++;if(defect(g,sign|e)==5)match++;
     if(!e)break;
    }
   }
  }
 }else{
  D low,h2,h5;
  int k0=scope==48?3:0;
  fill(18,k0,low);fill(19,2,h2);
  auto consider=[&](U F,U G){
   trial++;
   if(valid(F,F^G,true)){possible.insert({F,G});target.insert(F);}
  };
  if(scope==48)for(auto &[f,_]:h2){
   for(U x=f;x;x&=x-1){U g=f^(x&-x);if(low.contains(g))consider(f,g);}
  }else for(auto &[g,_]:low){
   for(U x=~g;x;x&=x-1){U f=g|(x&-x);if(h2.contains(f))consider(f,g);}
  }
  if(scope==49)fill(19,5,h5,&target);
  int last=scope==50?8:5;
  for(auto [F,G]:possible){
   const auto&v=low.at(G);const auto&a=h2.at(F);
   if(scope==49&&!h5.contains(F))continue;
   const auto&b=scope==49?h5.at(F):a;
   for(U h:v)for(U n:a)for(U p:b){
    U sign=norm(h^n^p^C[2],G),x=F^G;
    for(U e:{U(0),x}){phases++;if(defect(F,sign|e)==last)match++;}
   }
  }
 }
 printf("scope %d tested %llu; unsigned layouts %zu; requested last-family masks %zu; phase attempts %llu; compatible phases %llu\n",
 scope,(unsigned long long)trial,possible.size(),target.size(),(unsigned long long)phases,(unsigned long long)match);
 assert(!match);
}
