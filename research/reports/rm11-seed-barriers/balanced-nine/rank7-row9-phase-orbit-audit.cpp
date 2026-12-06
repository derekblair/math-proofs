#define main solver_main
#include "rank7-generic-projection-row9-phase-orbit.cpp"
#undef main
#include <random>
int main(){
 std::array<U,32>C{};
 for(int x=0;x<32;x++)for(int y=0;y<32;y++)if(pc(unsigned(x&y))&1)C[x]|=bit(y);
 std::mt19937 rng(8217);
 for(int i=0;i<500;i++){
  const U sub=i%3==0?0xfa0550af:~U(0); U f=rng()&sub;
  if(i%3==1)f&=rng();
  U target=rng();int k=(i*7)%15;
  Set A,B;
  spectra(f,0,C,[&](U g,U,U n){if(pc(g&~target)+2*pc(target&~g)==k)A.insert(n);});
  spatialPhases(f,target,k,C,[&](U n){const auto p=B.insert(n);assert(p.second);});
  assert(A==B);
 }
 puts("500 exact signed forward-phase orbit checks passed");
}
