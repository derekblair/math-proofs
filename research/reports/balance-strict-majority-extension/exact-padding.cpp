// Independent exact checker: no approximation, truncation or floating point.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <gmpxx.h>
using U=unsigned long;
using M=mpz_class;
constexpr U N=33554432,G=2848,A=5725;
static_assert(sizeof(U)>=8);
M choose(U n,U k){M z; mpz_bin_uiui(z.get_mpz_t(),n,k);return z;}
void check(U j,U r,int s,const M&den){
 const U k=r+j-1;
 const U lo=k>N?k-N:0;
 const U hi=std::min(G,k);
 M w=choose(k,lo)*choose(N+G-k,G-lo),total=0,atleast=0;
 for(U i=lo;;i++){
   total+=w;
   if(i>=j)atleast+=w;
   if(i==hi)break;
   const U num=(k-i)*(G-i),div=(i+1)*(N+i+1-k);
   mpz_mul_ui(w.get_mpz_t(),w.get_mpz_t(),num);
   mpz_divexact_ui(w.get_mpz_t(),w.get_mpz_t(),div);
 }
 assert(total==den);
 const M margin=s*(2*atleast-den);
 assert(10000000000000UL*margin>2*den);
}
int main(){
 const M den=choose(N+G,G);
 U last=A;
 for(U j=1;j<=G;j++){
   U r;
   if(!(std::cin>>r)||r<=last||r+1>N) return 1;
   last=r;
   check(j,r,-1,den);
   check(j,r+1,1,den);
 }
 U extra;
 if(std::cin>>extra) return 1;
 std::cout<<"verified "<<2*G<<" exact integer hypergeometric inequalities\n";
}
