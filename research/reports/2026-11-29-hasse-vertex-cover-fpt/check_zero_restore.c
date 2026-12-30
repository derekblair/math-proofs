/* One moveAll loop of zeroWord, on a nonempty unary BASE. PW can
   share the immutable page just transferred. Read one source bit
   afresh per live position, including on every reuse of the page.
   Python handles the empty tests and the change of control. */
#ifdef NDEBUG
#error "enable assertions"
#endif
#include <assert.h>
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>

enum { PW, BASE, LANES = 256, VECTORS = 32, PAGE = LANES*VECTORS };
static volatile __m256i cells[VECTORS];

static void pages(uint64_t count) {
    const __m256i ones = _mm256_set1_epi32(-1);
    __m256i a=ones, b=ones, c=ones, d=ones, e=ones, f=ones, g=ones, h=ones;
    for (uint64_t i = 0; i < count; ++i) {
        #pragma GCC unroll 4
        for (int j = 0; j < VECTORS; j += 8) {
#define POP(acc,k) __asm__ volatile("vpand %1, %0, %0" : "+x"(acc) : "m"(cells[j+k]))
            POP(a,0); POP(b,1); POP(c,2); POP(d,3);
            POP(e,4); POP(f,5); POP(g,6); POP(h,7);
#undef POP
        }
    }
    assert(_mm256_testc_si256(a&b&c&d&e&f&g&h, ones));
}

static void transfer(uint64_t n, int64_t fault) {
    const __m256i ones = _mm256_set1_epi32(-1);
    for (int j = 0; j < VECTORS; ++j) cells[j] = ones;
    uint64_t before = fault < 0 ? n/PAGE : (uint64_t)fault/PAGE;
    pages(before);
    if (fault >= 0) {
        __m256i flip = _mm256_setzero_si256();
        ((unsigned char *)&flip)[fault%LANES/8] = 1u << (fault%8);
        cells[fault%PAGE/LANES] = ones ^ flip;
        if (before < n/PAGE) {
            pages(1);
            cells[fault%PAGE/LANES] = ones;
            pages(n/PAGE-before-1);
        }
    }
    for (uint64_t i = 0; i < n%PAGE; i += LANES) {
        __m256i bits = cells[i/LANES];
        if (n%PAGE-i >= LANES) {
            assert(_mm256_testc_si256(bits, ones));
        } else {
            for (uint64_t k = 0; k < n%PAGE-i; ++k)
                assert(((unsigned char *)&bits)[k/8] & (1u << (k%8)));
        }
    }
}

int main(void) {
    uint64_t width, first, n, pw, base;
    int src, dst, bit, next, word;
    int64_t fault;
    assert(scanf("%" SCNu64 "%" SCNu64 "%" SCNu64, &width, &first, &n) == 3);
    assert(width <= (UINT64_C(1)<<60) && first < width && n && n <= width-first);
    assert(scanf("%" SCNu64 "%" SCNu64, &pw, &base) == 2);
    assert(pw == first && base == width-first);
    assert(scanf("%d%d%d%d%d", &src, &dst, &bit, &next, &word) == 5);
    assert(src == BASE && dst == PW && bit == 1 && next == 1);
    assert(word == (5+2)*5+3+bit);
    assert(scanf("%" SCNd64, &fault) == 1);
    assert(fault == -1 || (fault >= 0 && (uint64_t)fault < n));
    transfer(n, fault);
    printf("%" PRIu64 " %d %" PRIu64 " %" PRIu64 "\n", n, word, pw+n, base-n);
    return 0;
}
