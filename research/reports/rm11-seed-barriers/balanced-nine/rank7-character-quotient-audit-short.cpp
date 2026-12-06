#define main solver_main
#include "rank7-generic-projection-character-quotient.cpp"
#undef main
#include <random>
int main(){
 std::mt19937 gen(8029561);
 std::array<U,32>C{};
 for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(pc(y&x)&1)C[y]|=bit(x);
 int tests=0;
 for(int t=0;t<66;t++){
  U q=0;
  const int m=t%19;
  while(pc(q)<m)q|=bit(gen()%32);
  const int d=(t/19)%3;
  std::array<Set,33> ref;
  spectra(q,d,C,[&](U f,U){ref[pc(f)].insert(f);});
  for(int w=0;w<=32;w++){
   Set out;
   spectraSupport(q,d,w,C,[&](U f){out.insert(f);});
   assert(out==ref[w]);tests++;
  }
 }
 printf("%d exact differential support-bank checks passed\n",tests);
}
