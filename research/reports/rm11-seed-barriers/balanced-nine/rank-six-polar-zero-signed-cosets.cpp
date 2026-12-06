#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <immintrin.h>

using U = std::uint32_t;
constexpr std::array<unsigned,33> S = {4,5,7,8,10,11,12,13,14,23,31,40,44,55,59,82,90,98,102,115,127,145,153,160,164,178,190,208,216,226,230,242,254};
constexpr int chi(unsigned x, unsigned y) { return (std::popcount(x & y)&1) ? -1 : 1; }
using Mask = std::uint32_t;
// Greedily select an independent set of nine lifted affine columns.
// For every sign vector, addition of one affine evaluation makes all
// these nine bits zero in exactly one way.
int main() {
    std::array<unsigned,9> piv{};
    std::array<unsigned,24> free{};
    unsigned r=0, m=0;
    for (unsigned x:S) {
        unsigned u=x|256;
        for (int i=8;i>=0;--i) if (u>>i&1U) {
            if (piv[i]) u^=piv[i]; else {piv[i]=u; ++r; break;}
        }
        if (!u) { assert(m<free.size()); free[m++]=x; }
    }
    assert(r==9 && m==24);
    alignas(32) std::array<unsigned char,256> initial{};
    alignas(32) unsigned char delta[24][2][256]{};
    for (int y=0;y<256;++y) {
        int w=0; for (auto x:S) w+=chi(x,y);
        initial[y]=(w%3+3)%3;
        for (int j=0;j<24;++j) {
            const auto d = (chi(free[j],y)==1) ? 1 : 2;
            delta[j][0][y]=d;
            delta[j][1][y]=3-d;
        }
    }
    const auto zero=_mm256_setzero_si256();
    const auto two=_mm256_set1_epi8(2);
    const auto three=_mm256_set1_epi8(3);
    __m256i v[8];
    for(int k=0;k<8;++k) v[k]=_mm256_load_si256((const __m256i*)&initial[32*k]);
    std::array<std::uint64_t,257> histogram{};
    Mask sign=0;
    for(Mask i=0;i<(1U<<24);++i) {
        if(i) {
            unsigned j=std::countr_zero(i);
            const unsigned old=sign>>j&1U;
            sign^=1U<<j;
            const auto* d=delta[j][old];
            for(int k=0;k<8;++k) {
                v[k]=_mm256_add_epi8(v[k],_mm256_load_si256((const __m256i*)&d[32*k]));
                v[k]=_mm256_sub_epi8(v[k],_mm256_and_si256(three,_mm256_cmpgt_epi8(v[k],two)));
            }
        }
        unsigned n=0;
        for(int k=0;k<8;++k) n+=std::popcount(U(_mm256_movemask_epi8(_mm256_cmpeq_epi8(v[k],zero))));
        ++histogram[n];
        if (n==10 || i%16381==0) {
            unsigned check=0;
            for (unsigned y=0;y<256;++y) {
                int w=0;
                for(unsigned x:S) w+=chi(x,y);
                for(unsigned j=0;j<24;++j) if(sign>>j&1U) w-=2*chi(free[j],y);
                check+=(w%3==0);
            }
            assert(check==n);
            if(n==10) std::printf("live %u\n",sign);
        }
    }
    for(unsigned i=0;i<=256;++i) if(histogram[i]) std::printf("count %u %llu\n",i,(unsigned long long)histogram[i]);
    std::printf("terminal %u ten %llu\n",1U<<24,(unsigned long long)histogram[10]);
}
