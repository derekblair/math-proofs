#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <map>
#include <vector>
namespace VC4 {
using V=std::vector<int>;
using W=uint64_t;
using I=__uint128_t;
using C=std::array<int,4>;
using Poly=std::vector<std::pair<unsigned,W>>;
using Pack=std::array<Poly,2>;

struct Tables {
 std::array<C,2> chamber;
 std::array<I,30> fact;
 std::vector<W> scratch;
 std::vector<Pack> base;
 Pack cache[31];
 bool valid[31]={true};

 Tables(const V& d,const std::vector<V>& T):scratch(1<<20) {
  const C first={0,1,2,3};
  C a=first;unsigned k=0;
  do{
   int seen=0;bool ok=true;
   for(int i:a){if(d[i]&~seen)ok=false;seen|=1<<i;}
   if(ok){assert(k<2);chamber[k++]=a;}
  }while(std::next_permutation(a.begin(),a.end()));
  assert(k==2);
  fact[0]=1;for(unsigned i=1;i<fact.size();i++)fact[i]=i*fact[i-1];
  cache[0]={Poly{{0,1}},Poly{{0,1}}};
  for(const V& d:T)base.push_back(factor(d));
 }
 unsigned key(const std::array<int,5>& g) const {
  return g[0]|(g[1]<<5)|(g[2]<<10)|(g[3]<<15);
 }
 Pack factor(const V& d) const {
  std::array<int,5> gaps={};
  Pack P;
  for(int c=0;c<2;c++){
   std::map<unsigned,W> m;
   auto go=[&](auto&&self,int s,int j)->void{
    if(s==(1<<d.size())-1){
     W num=d.size()==6?2:1;
     for(int z:gaps)if(z==2)num/=2;
     m[key(gaps)]+=num;return;
    }
    for(int i=0;i<(int)d.size();i++)if(!(s>>i&1)&&!(d[i]&~s)){
     if(i<4){if(j<4&&chamber[c][j]==i)self(self,s|1<<i,j+1);}
     else {gaps[j]++;self(self,s|1<<i,j);gaps[j]--;}
    }
   };
   go(go,0,0);
   for(auto [x,y]:m)P[c].emplace_back(x,y);
  }
  return P;
 }
 Poly mul(const Poly& A,const Poly& B) {
  std::vector<unsigned> active;
  for(auto [a,x]:A)for(auto [b,y]:B){
   unsigned s=a+b;assert(s<scratch.size());
   if(!scratch[s])active.push_back(s);
   scratch[s]+=x*y;
  }
  Poly P;P.reserve(active.size());
  for(unsigned s:active){P.emplace_back(s,scratch[s]);scratch[s]=0;}
  return P;
 }
 void invalidate(unsigned i){assert(i<31);valid[i]=false;}
 const Pack& prefix(const V& chosen,unsigned r){
  if(!valid[r]){
   const auto&B=prefix(chosen,r-1);
   for(int c=0;c<2;c++)cache[r][c]=mul(B[c],base[chosen[r-1]][c]);
   valid[r]=true;
  }
  return cache[r];
 }
 I moment(const Poly& P,unsigned s)const{
  assert(s<=25);I out=0;
  for(auto [x,c]:P){
   I f=c;int a=s;
   for(int j=0;j<4;j++){unsigned g=x&31;a-=g;f*=fact[g];x>>=5;}
   assert(a>=0&&a<=25);
   out+=f*fact[a];
  }
  return out;
 }
 std::array<I,2> split(const V& chosen,unsigned n){
  auto &P=prefix(chosen,chosen.size());
  return {moment(P[0],n-4),moment(P[1],n-4)};
 }
};
}
