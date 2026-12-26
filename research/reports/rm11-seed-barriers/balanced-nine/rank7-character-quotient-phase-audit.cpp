#define main solver_main
#include "rank7-generic-projection-character-quotient.cpp"
#undef main
#include <random>
int main(){
 std::mt19937 gen(382401);
 std::array<U,32>C{};
 for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(pc(y&x)&1)C[y]|=bit(x);
 int tests=0;
 for(int t=0;t<160;t++){
  U q=0; const int m=t%13;
  while(pc(q)<m)q|=bit(gen()%32);
  const int d=(t/13)%3,w=14+(t*3)%15;
  std::set<uint64_t> r,s;
  spectra(q,d,C,[&](U f,U n){if(pc(f)==w)r.insert(uint64_t(n)<<32|f);});
  spectraSupport(q,d,w,C,[&](U f,U n){s.insert(uint64_t(n)<<32|f);});
  assert(r==s);tests++;
 }
 printf("%d exact signed-bank differential checks passed\n",tests);
}
