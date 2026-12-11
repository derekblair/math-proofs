#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>

using Word = std::uint64_t;
using Bits = std::uint32_t;
constexpr std::array<unsigned,33> S = {4,5,7,8,10,11,12,13,14,23,31,40,44,55,59,82,90,98,102,115,127,145,153,160,164,178,190,208,216,226,230,242,254};
int main() {
    // Use the reversed choice of normalization basis, independent of
    // the AVX2 lexicographic lifted-column elimination.
    std::array<bool,512> span{};
    span[0]=true;
    unsigned rank=0, m=0;
    std::array<unsigned,24> free{};
    for (auto i=S.rbegin(); i!=S.rend(); ++i) {
        const unsigned b=*i|256;
        if (span[b]) { assert(m<free.size()); free[m++]=*i; continue; }
        auto prev=span;
        for (unsigned u=0;u<512;++u) if(prev[u]) span[u^b]=true;
        ++rank;
    }
    assert(rank==9 && m==24);
    std::array<Word,4> one{},two{};
    const auto parity=[](unsigned x,unsigned y) { return std::popcount(x&y)&1; };
    std::array<std::array<Word,4>,24> neg{};
    for(unsigned y=0;y<256;++y) {
        unsigned k=0; for(unsigned x:S) k+=parity(x,y);
        const Word bit=Word(1)<<(y%64);
        const unsigned r=(99-2*k)%3;
        if(r==1) one[y/64]|=bit;
        if(r==2) two[y/64]|=bit;
        for(unsigned j=0;j<24;++j) if(parity(free[j],y)) neg[j][y/64]|=bit;
    }
    std::array<std::uint64_t,257> histogram{};
    for(Bits i=0;i<(1U<<24);++i) {
        if(i) {
            unsigned j=std::countr_zero(i);
            Bits gray=i^(i>>1);
            // New negative flips subtract 2 chi = chi (mod 3).
            for(unsigned q=0;q<4;++q) {
                Word n=neg[j][q];
                if(!(gray>>j&1U)) n=~n;
                Word a=one[q], b=two[q], z=~(a|b);
                one[q]=(z&~n)|(b&n);
                two[q]=(a&~n)|(z&n);
            }
        }
        unsigned n=0;
        for(unsigned q=0;q<4;++q) n+=std::popcount(~(one[q]|two[q]));
        ++histogram[n];
    }
    for(unsigned i=0;i<=256;++i) if(histogram[i]) std::printf("count %u %llu\n",i,(unsigned long long)histogram[i]);
    std::printf("terminal %u ten %llu\n",1U<<24,(unsigned long long)histogram[10]);
}
