#define main rank7_solver_entry_for_test
#include "rank7-generic-projection-vector-lift.cpp"
#undef main
#include <random>
int main(){
 for(unsigned u=0;u<16;u++)assert(spread(uint64_t(1)<<u)==(uint64_t(1)<<(4*u)));
 std::mt19937 gen(0x26C2);
 auto test = [&](const U*F,const U*N){
  auto b=vectorInverse(F,N);
  unsigned ones=0;U seen=0,multi=0,all=~U(0),odd=0;int mass=0;
  for(unsigned h=0;h<4;h++){multi|=seen&F[h];seen|=F[h];all&=F[h];odd^=F[h]&N[h];mass+=pc(F[h]);}
  for(unsigned u=0;u<32;u++)for(unsigned t=0;t<4;t++){
   int v=0;
   for(unsigned h=0;h<4;h++)if(F[h]>>u&1)
    v+=(1-2*int(N[h]>>u&1))*(1-2*(pc(h&t)&1));
   const unsigned x=(u<<2)|t;
   assert(bool((b[x/64]>>(x%64))&1)==(v%3!=0));
   ones+=v%3!=0;
  }
  assert(int(ones)==mass+3*(pc(seen&~multi)-pc(all&~odd)));
 };
 for(unsigned j=0;j<81;j++){
  U F[4]{},N[4]{};unsigned k=j;
  for(int h=0;h<4;h++){unsigned x=k%3;k/=3;F[h]=x?~0U:0;N[h]=x==2?~0U:0;}
  test(F,N);
 }
 for(int j=0;j<50000;j++){
  U F[4],N[4];for(int h=0;h<4;h++){F[h]=U(gen());N[h]=U(gen())&F[h];}
  test(F,N);
 }
 printf("Exact scalar/vector inverse and cardinality matches: 81 exhaustive local trits and 50000 seeded full masks.\n");
}
