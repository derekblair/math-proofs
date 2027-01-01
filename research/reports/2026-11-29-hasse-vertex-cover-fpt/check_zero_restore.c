/* One uniform run of moveAll or forkAll. Default to the zeroWord
   restore (ones). --zeros selects a move and --fork-zeros a copy.
   The fork has already copied the low one to both destinations.
   The destination shares the immutable page. Read one source bit
   afresh per live position, including on every reuse of the page.
   Python handles the empty tests and the change of control. */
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
#include <string.h>

enum { DST, SRC, LANES = 256, VECTORS = 32, PAGE = LANES*VECTORS };
static volatile __m256i cells[VECTORS];

static inline void read_pages(uint64_t count, int bit) {
    const __m256i fill = _mm256_set1_epi32(-bit);
    __m256i a=fill, b=fill, c=fill, d=fill, e=fill, f=fill, g=fill, h=fill;
    for (uint64_t i = 0; i < count; ++i) {
        #pragma GCC unroll 4
        for (int j = 0; j < VECTORS; j += 8) {
#define READ(op,acc,k) __asm__ volatile(op " %1, %0, %0" : "+x"(acc) : "m"(cells[j+k]))
#define POP(acc,k) do { if (bit) READ("vpand",acc,k); else READ("vpor",acc,k); } while (0)
            POP(a,0); POP(b,1); POP(c,2); POP(d,3);
            POP(e,4); POP(f,5); POP(g,6); POP(h,7);
#undef POP
#undef READ
        }
    }
    if (bit) {
        assert(_mm256_testc_si256(a&b&c&d&e&f&g&h, fill));
    } else {
        __m256i any = a|b|c|d|e|f|g|h;
        assert(_mm256_testz_si256(any, any));
    }
}

/* Split only complete immutable page reads within one transfer. A short
   last block still reads its exact page count. The implicit barrier and
   all validity checks precede fault injection, tail reads and the one
   height update. Without -fopenmp the same routine stays serial. */
static void pages(uint64_t count, int bit) {
#ifdef _OPENMP
    const uint64_t block = 65536;
    if (count > block) {
        uint64_t checked = 0;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:checked)
        for (uint64_t first = 0; first < count; first += block) {
            uint64_t n = count-first < block ? count-first : block;
            read_pages(n, bit);
            checked += n;
        }
        assert(checked == count);
        return;
    }
#endif
    read_pages(count, bit);
}

static void transfer(uint64_t n, int64_t fault, int bit) {
    const __m256i fill = _mm256_set1_epi32(-bit);
    for (int j = 0; j < VECTORS; ++j) cells[j] = fill;
    uint64_t before = fault < 0 ? n/PAGE : (uint64_t)fault/PAGE;
    pages(before, bit);
    if (fault >= 0) {
        __m256i flip = _mm256_setzero_si256();
        ((unsigned char *)&flip)[fault%LANES/8] = 1u << (fault%8);
        cells[fault%PAGE/LANES] = fill ^ flip;
        if (before < n/PAGE) {
            pages(1, bit);
            cells[fault%PAGE/LANES] = fill;
            pages(n/PAGE-before-1, bit);
        }
    }
    for (uint64_t i = 0; i < n%PAGE; i += LANES) {
        __m256i bits = cells[i/LANES];
        if (n%PAGE-i >= LANES) {
            assert(bit ? _mm256_testc_si256(bits, fill) : _mm256_testz_si256(bits, bits));
        } else {
            for (uint64_t k = 0; k < n%PAGE-i; ++k)
                assert(((((unsigned char *)&bits)[k/8] >> (k%8)) & 1) == bit);
        }
    }
}

/* Register order one, aux, tmp. Both destinations have one buried
   bit. The source has only zeros left. Check both pushes but read
   the input once, as in the parsed forkAll instruction. */
static int fork_zeros(void) {
    uint64_t width, n, one, aux, tmp;
    int src, a, b, bit, next, word;
    int64_t fault;
    assert(scanf("%" SCNu64 "%" SCNu64, &width, &n) == 2);
    assert(scanf("%" SCNu64 "%" SCNu64 "%" SCNu64, &one, &aux, &tmp) == 3);
    assert(width <= (UINT64_C(1)<<60) && n && n <= one && one < width);
    assert(aux == width-one && tmp == aux);
    assert(scanf("%d%d%d%d%d%d", &src, &a, &b, &bit, &next, &word) == 6);
    assert(src == 0 && a == 1 && b == 2 && bit == 0 && next == 1);
    assert(word == ((5+1)*5+3)*5+3);
    assert(scanf("%" SCNd64, &fault) == 1);
    assert(fault == -1 || (fault >= 0 && (uint64_t)fault < n));
    transfer(n, fault, 0);
    printf("%" PRIu64 " %d %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
           n, word, one-n, aux+n, tmp+n);
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "--fork-zeros")) return fork_zeros();
    assert(argc == 1 || (argc == 2 && !strcmp(argv[1], "--zeros")));
    uint64_t width, first, n, dst_height, src_height;
    int src, dst, bit, next, word;
    int64_t fault;
    assert(scanf("%" SCNu64 "%" SCNu64 "%" SCNu64, &width, &first, &n) == 3);
    assert(width <= (UINT64_C(1)<<60) && first < width && n && n <= width-first);
    assert(scanf("%" SCNu64 "%" SCNu64, &dst_height, &src_height) == 2);
    assert(dst_height == first && src_height == width-first);
    assert(scanf("%d%d%d%d%d", &src, &dst, &bit, &next, &word) == 5);
    assert(src == SRC && dst == DST && bit == (argc == 1) && next == 1);
    assert(word == (5+1+bit)*5+3+bit);
    assert(scanf("%" SCNd64, &fault) == 1);
    assert(fault == -1 || (fault >= 0 && (uint64_t)fault < n));
    transfer(n, fault, bit);
    printf("%" PRIu64 " %d %" PRIu64 " %" PRIu64 "\n", n, word, dst_height+n, src_height-n);
    return 0;
}
