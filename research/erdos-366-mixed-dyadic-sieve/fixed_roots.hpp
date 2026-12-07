#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <numeric>
namespace FixedRoots {
using Word=uint64_t;
using Wide=__uint128_t;
inline Word mul(Word a,Word b,Word p){return Wide(a)*b%p;}
inline Word pw(Word a,Word e,Word p){
 Word z=1;
 for(;e;e>>=1,a=mul(a,a,p))if(e&1)z=mul(z,a,p);
 return z;
}
// Only q in {2,3,5}; b is coprime to q. Invert q modulo b
// by finding a multiple of b congruent to -1 modulo q.
inline Word invq(Word q,Word b){
 if(b==1)return 0;
 for(Word k=0;k<q;k++)if((Wide(k)*b+1)%q==0)return (Wide(k)*b+1)/q;
 assert(false);return 0;
}
struct Roots{
 std::array<int,5> r{};
 unsigned cnt=0;
};
struct PrimeExponent{
 Word p,q,T,b,c,g=1,omega=1,ginv=1;
 explicit PrimeExponent(Word p0,Word q0):p(p0),q(q0),T(1),b(p-1){
  while(b%q==0){b/=q;T*=q;}
  c=invq(q,b);
  if(T==1)return;
  Word eta=p-1;
  if(pw(eta,(p-1)/q,p)==1){
   Word lo=0,hi=p;
   while(lo+1<hi){Word m=(lo+hi)/2;if(Wide(m)*m<p)lo=m;else hi=m;}
   Word j=hi;
   // Deterministic small nonresidue: the square-root bound follows
   // from comparing two of 0,a,...,j*a modulo p.
   eta=2;
   while(eta<=j&&pw(eta,(p-1)/q,p)==1)++eta;
   assert(eta<=j);
  }
  g=pw(eta,b,p);
  omega=pw(g,T/q,p);
  assert(omega!=1&&pw(omega,q,p)==1&&pw(g,T,p)==1);
  ginv=pw(g,p-2,p);
 }
 Roots roots(Word y)const{
  assert(y>0&&y<p);
  Word r=pw(y,c,p);
  Roots out;
  if(T==1){out.r[out.cnt++]=r;assert(pw(r,q,p)==y);return out;}
  Word log=0,z=mul(y,pw(pw(r,q,p),p-2,p),p);
  for(Word step=1,power=T/q;step<T;step*=q,power/=q){
   Word target=pw(z,power,p),a=1,j=0;
   for(;j<q;j++,a=mul(a,omega,p))if(a==target)break;
   assert(j<q);
   log+=j*step;
   z=mul(z,pw(ginv,j*step,p),p);
  }
  assert(z==1);
  if(log%q)return out;
  Word a=mul(r,pw(g,log/q,p),p);
  for(Word j=0;j<q;j++,a=mul(a,omega,p)){
   assert(pw(a,q,p)==y);
   out.r[out.cnt++]=a;
  }
  return out;
 }
};
struct Prime{
 Word p;
 PrimeExponent e2,e3,e5;
 explicit Prime(Word P):p(P),e2(P,2),e3(P,3),e5(P,5){}
 Roots roots(int e,Word y)const{
  if(e==3)return e3.roots(y);
  if(e==5)return e5.roots(y);
  assert(e==4);
  auto a=e2.roots(y);Roots T;
  for(unsigned i=0;i<a.cnt;i++){
   auto s=e2.roots(a.r[i]);
   for(unsigned j=0;j<s.cnt;j++){assert(T.cnt<T.r.size());T.r[T.cnt++]=s.r[j];}
  }
  return T;
 }
};
} // namespace FixedRoots
