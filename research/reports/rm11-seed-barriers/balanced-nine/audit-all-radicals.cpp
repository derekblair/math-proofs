// Independent whole-table differential, GCC/Clang C++20; keep assertions.
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
int main() {
  constexpr unsigned limit=1u<<21;
  std::array<std::array<unsigned,7>,7> edge{};
  unsigned t=0;
  for (int i=0;i<7;++i) for (int j=i+1;j<7;++j)
    edge[i][j]=edge[j][i]=1u<<t++;
  std::vector<uint8_t> count(limit), first(limit);
  // Enumerate by kernel vector, rather than by matrix. Delete one vertex
  // p with z_p=1; free edges give every A with Az=0 exactly once.
  for (unsigned z=1;z<128;++z) {
    const int p=std::countr_zero(z);
    std::array<unsigned,15> changes{};
    unsigned b=0;
    for (int i=0;i<7;++i) for (int j=i+1;j<7;++j) if (i!=p&&j!=p) {
      changes[b++]=edge[i][j]^((z>>j&1)?edge[i][p]:0)^((z>>i&1)?edge[j][p]:0);
    }
    assert(b==15);
    unsigned m=0;
    for (unsigned i=0;i<(1u<<15);++i) {
      if (i) m^=changes[std::countr_zero(i)]; // Gray-code toggle
      if (!count[m]) first[m]=z;
      ++count[m];
    }
  }
  std::array<unsigned,128> histogram{};
  for (unsigned a=0;a<limit;++a) {
    ++histogram[count[a]];
    std::array<unsigned,7> M{},basis{};
    for(int i=0;i<7;i++) for(int j=i+1;j<7;j++) if (a&edge[i][j]) {
      M[i]|=1u<<j; M[j]|=1u<<i;
    }
    int width=0;
    for(auto row:M) while(row) {
      int i=std::countr_zero(row);
      if(basis[i]) row^=basis[i]; else {basis[i]=row;++width;break;}
    }
    assert((1u<<(7-width))==unsigned(count[a])+1);
    if(width!=6) continue;
    unsigned z=0;
    for(int i=6;i>=0;i--) if(!basis[i]||(std::popcount(basis[i]&z)&1)) z|=1u<<i;
    assert(z==first[a]);
    const unsigned u=z;
    unsigned low=0, direct=0;
    for(int i=0;i<7;i++) if(z>>i&1) low^=std::popcount(M[i]&z&((1u<<i)-1))&1;
    for(int i=0;i<7;i++) for(int j=i+1;j<7;j++) if((u>>i&u>>j)&1) direct^=bool(a&edge[i][j]);
    assert(low==direct);
  }
  unsigned total=0;
  for(unsigned i=0;i<histogram.size();++i) if(histogram[i]) {
    total+=histogram[i];
    std::printf("nonzero-kernel %u matrices %u\n",i,histogram[i]);
  }
  assert(total==limit);
  std::printf("terminal %u\n",total);
}
