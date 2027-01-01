/* Continue the paired test/body of zeroWord, starting on a transfer.
   The source and BASE share immutable pages of true bits. Each live
   bit is read afresh from PW. Each emitted bit is written to a page
   of Z and checked by reading it back before that page is reused.
   This checks two positions per lane, sharing control across a slice. */
#ifdef NDEBUG
#error "enable assertions"
#endif
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
/* Validation failure is an expected rejection (fault-injection tests feed
   mutated inputs hundreds of times per run): exit nonzero instead of
   assert-abort, which floods systemd-coredump with SIGABRT records. */
#undef assert
#define assert(x) do { if (!(x)) { fprintf(stderr, "Assertion failed: %s:%d: %s\n", __FILE__, __LINE__, #x); exit(1); } } while (0)
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>

enum { PW, BASE, Z, LANES = 256, VECTORS = 32, PAGE = LANES*VECTORS };
static volatile __m256i source[VECTORS], emitted[VECTORS];

/* A damaged source or emitted bit leaves a sticky error until the
   final test. Neither memory operand can be hoisted across reuses. */
static void pages(uint64_t count, __m256i digit) {
    const __m256i ones = _mm256_set1_epi32(-1);
    __m256i a=ones, b=ones, c=ones, d=ones;
    __m256i e=digit, f=digit, g=digit, h=digit;
    for (uint64_t i = 0; i < count; ++i) {
        #pragma GCC unroll 8
        for (int j = 0; j < VECTORS; j += 4) {
#define POP(acc,k) __asm__ volatile("vpand %1, %0, %0" : "+x"(acc) : "m"(source[j+k]))
#define READ(acc,k) __asm__ volatile("vpor %1, %0, %0" : "+x"(acc) : "m"(emitted[j+k]))
            POP(a,0); emitted[j]   = digit;
            POP(b,1); emitted[j+1] = digit;
            POP(c,2); emitted[j+2] = digit;
            POP(d,3); emitted[j+3] = digit;
            READ(e,0); READ(f,1); READ(g,2); READ(h,3);
#undef POP
#undef READ
        }
    }
    assert(_mm256_testc_si256(a&b&c&d, ones));
    assert(_mm256_testz_si256(e|f|g|h, ones));
}

/* Also used for the one reuse with a deliberately corrupted bit. */
static void partial(uint64_t n, __m256i digit, int tape, int64_t fault) {
    assert(n <= PAGE);
    for (uint64_t i = 0; i < n; i += LANES) {
        uint64_t j = i/LANES;
        __m256i out = digit;
        if (fault >= 0 && (uint64_t)fault/LANES == j) {
            __m256i flip = _mm256_setzero_si256();
            ((unsigned char *)&flip)[fault%LANES/8] = 1u << (fault%8);
            if (tape == PW) source[j] ^= flip;
            if (tape == Z) out ^= flip;
        }
        __m256i live = source[j];
        emitted[j] = out;
        __m256i bad = ~live | emitted[j];
        if (n-i >= LANES) {
            assert(_mm256_testz_si256(bad, bad));
        } else {
            for (uint64_t k = 0; k < n-i; ++k)
                assert(!(((unsigned char *)&bad)[k/8] & (1u << (k%8))));
        }
    }
}

int main(void) {
    uint64_t width, first, n, pw, base, z;
    int pc, words[2], tape, bit = 0;
    int64_t fault;
    assert(scanf("%" SCNu64 "%" SCNu64 "%" SCNu64, &width, &first, &n) == 3);
    assert(width <= (UINT64_C(1)<<60) && first < width && n && n <= width-first);
    assert(scanf("%d%" SCNu64 "%" SCNu64 "%" SCNu64, &pc, &pw, &base, &z) == 4);
    assert(pc == 0 && pw == width-first && base == first && z == first);
    for (int i = 0; i < 2; ++i) {
        int src, dst, next, expected;
        assert(scanf("%d%d%d%d%d", &src, &dst, &bit, &next, &expected) == 5);
        assert(src == (i ? -1 : PW) && dst == (i ? Z : BASE));
        assert(bit == 1-i && next == 1-i);
        words[i] = (i ? 1 : 5+2)*5 + 3 + bit;
        assert(words[i] == expected);
    }
    assert(scanf("%d%" SCNd64, &tape, &fault) == 2);
    assert((tape == -1 && fault == -1) ||
           ((tape == PW || tape == Z) && fault >= 0 && (uint64_t)fault < n));
    for (int j = 0; j < VECTORS; ++j) source[j] = _mm256_set1_epi32(-1);
    const __m256i digit = _mm256_set1_epi32(-bit);
    if (fault >= 0 && (uint64_t)fault/PAGE < n/PAGE) {
        uint64_t before = (uint64_t)fault/PAGE;
        pages(before, digit);
        partial(PAGE, digit, tape, fault%PAGE);
        source[fault%PAGE/LANES] = _mm256_set1_epi32(-1);
        pages(n/PAGE-before-1, digit);
        fault = -1;
    } else {
        pages(n/PAGE, digit);
    }
    partial(n%PAGE, digit, tape, fault%PAGE);
    printf("%" PRIu64 " %d %d %d %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
           2*n, words[0], words[1], pc, pw-n, base+n, z+n);
    return 0;
}
