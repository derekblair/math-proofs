#define main solver_main
#include "rank7-generic-projection-streamed-quotient.cpp"
#undef main
int main(){
 std::array<U,32>C{};
 for(int x=0;x<32;x++)for(int y=0;y<32;y++)if(pc(unsigned(x&y))&1)C[x]|=bit(y);
 constexpr U Q[4]={130650,21194300,22147242,21613718};
 constexpr int col[4][5]={{1,2,4,8,16},{1,2,4,8,16},{4,5,3,8,16},{3,2,4,8,16}};
 constexpr int a[]{0,0,0,0}; constexpr int base[]{0,1,1,1};
 auto late=[](const std::array<int,32>&B,U m){U r=0;for(;m;m&=m-1)r|=bit(B[std::countr_zero(m)]);return r;};
 int n=0;
 for(int j=0;j<4;j++){
  std::array<int,32> M{},dual{};
  for(int y=0;y<32;y++)for(int i=0;i<5;i++)if(y>>i&1)M[y]^=col[j][i];
  for(int x=0;x<32;x++)for(int z=0;z<32;z++){
   bool ok=true;
   for(int y=0;y<32;y++)if((pc(unsigned(x&y))^pc(unsigned(z&M[y])))&1){ok=false;break;}
   if(ok)dual[x]=z;
  }
  std::array<int,32>T=M;for(int&i:T)i^=a[j];assert(late(T,Q[base[j]])==Q[j]);
  for(int d=0;d<=2;d++){
   std::array<Set,33> mapped,real;
   spectra(Q[base[j]],d,C,[&](U f,U){mapped[pc(f)].insert(late(dual,f));});
   spectra(Q[j],d,C,[&](U f,U){real[pc(f)].insert(f);});
   assert(mapped==real);n+=33;
  }
 }
 printf("%d exact equality checks for affine-transported support banks\n",n);
}
