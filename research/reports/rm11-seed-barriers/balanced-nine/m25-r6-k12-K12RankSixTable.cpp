#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
int main(int argc,char**argv){
 assert(argc==2);
 std::array<std::array<int,7>,7> e{};int edges=0;
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)e[i][j]=e[j][i]=edges++;
 assert(edges==21);
 std::vector<uint8_t> table(1u<<21),radical(1u<<21),count(1u<<21);
 for(unsigned code=0;code<table.size();code++){
  std::array<unsigned,7>a{},R{};
  for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)if(code>>e[i][j]&1){a[i]|=1u<<j;a[j]|=1u<<i;}
  int width=0;
  for(unsigned row:a)while(row){
   int i=std::countr_zero(row);
   if(R[i])row^=R[i];else{R[i]=row;width++;break;}
  }
  if(width!=6)continue;
  unsigned z=0;
  for(int i=6;i>=0;i--)if(!R[i]||(std::popcount(R[i]&z)&1))z|=1u<<i;
  assert(z);
  int h=0;for(int i=0;i<7;i++)if(z>>i&1)h^=std::popcount(a[i]&z&((1u<<i)-1))&1;
  table[code]=2*z+h;
 }
 // Independent, transposed reconstruction of every radical.
 // Fix nonzero z and a pivot coordinate b with z_b=1.
 // Freely choose the fifteen edges not incident to b. Each such
 // edge ij forces ib iff z_j=1, and jb iff z_i=1.
 unsigned long long assignments=0;
 for(unsigned z=1;z<128;z++){
  int b=std::countr_zero(z);
  std::array<unsigned,15> gen{};int n=0;
  for(int i=0;i<7;i++)if(i!=b)for(int j=i+1;j<7;j++)if(j!=b){
   unsigned g=1u<<e[i][j];
   if(z>>j&1)g^=1u<<e[i][b];
   if(z>>i&1)g^=1u<<e[j][b];
   gen[n++]=g;
  }
  assert(n==15);
  unsigned code=0;
  for(unsigned i=0;i<(1u<<15);i++){
   if(i)code^=gen[std::countr_zero(i)];
   ++count[code];radical[code]=z;assignments++;
  }
 }
 unsigned valid=0;
 for(unsigned code=0;code<table.size();code++){
  assert(count[code]);
  if(count[code]!=1){assert(!table[code]);continue;}
  unsigned z=radical[code];int h=0;
  for(int i=0;i<7;i++)if(z>>i&1)for(int j=i+1;j<7;j++)if(z>>j&1)h^=(code>>e[i][j])&1;
  assert(table[code]==2*z+h);valid++;
 }
 FILE* out=std::fopen(argv[1],"wb");assert(out&&std::fwrite(table.data(),1,table.size(),out)==table.size());
 assert(std::fclose(out)==0);
 std::printf("independent phase-table audit: %zu alternating matrices; %llu radical incidences; %u rank-six matrices\n",table.size(),assignments,valid);
}
