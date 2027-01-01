/* Bit-parallel replay of part of one self-loop of finishWidth.
   Represent unary stacks as lengths over repeated immutable pages of
   true bits. When a page is transferred, either or both destinations
   can refer to that same page. A bit of the page is popped and tested
   once per successful transition, including on every reuse. There is
   no charge for padding and no reuse of a test across positions. */
#ifdef NDEBUG
#error "doubling replay requires assertions"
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

enum { PW = 6, TMP = 8, AUX = 9, MAX_M = 66283, LANES = 256,
       VECTORS = 64, PAGE = LANES*VECTORS };
static volatile __m256i cells[VECTORS];

/* The accumulators retain a zero in every lane with a bad pop. The
   memory operand and volatile asm require a fresh 256-bit test each
   time through the loop. No register other than the accumulator changes. */
static uint64_t transfer(uint64_t n, int64_t fault) {
    const __m256i ones = _mm256_set1_epi32(-1);
    __m256i a=ones, b=ones, c=ones, d=ones, e=ones, f=ones, g=ones, h=ones;
    for (int i = 0; i < VECTORS; ++i) cells[i] = ones;
    uint64_t full = n/PAGE, page = 0;
    if (fault >= 0) {
        /* Run the pages before the fault with clean bits. Then flip
           precisely one input bit on the selected page. */
        assert((uint64_t)fault < n);
        full = (uint64_t)fault/PAGE;
    }
    for (;;) {
        for (; page < full; ++page) {
            #pragma GCC unroll 8
            for (int j = 0; j < VECTORS; j += 8) {
#define POP(z,k) __asm__ volatile("vpand %1, %0, %0" : "+x"(z) : "m"(cells[j+k]))
                POP(a,0); POP(b,1); POP(c,2); POP(d,3);
                POP(e,4); POP(f,5); POP(g,6); POP(h,7);
#undef POP
            }
        }
        assert(_mm256_testc_si256(a&b&c&d&e&f&g&h, ones));
        if (fault < 0) break;
        __m256i flip = _mm256_setzero_si256();
        ((unsigned char *)&flip)[fault%LANES/8] = 1u << (fault%8);
        cells[fault%PAGE/LANES] = _mm256_xor_si256(ones, flip);
        if (page*PAGE + PAGE <= n) ++full;
        fault = -1;
    }
    uint64_t issued = page*PAGE;
    for (int j = 0; issued < n; ++j) {
        __m256i bits = cells[j];
        uint64_t live = n-issued < LANES ? n-issued : LANES;
        if (live == LANES) {
            assert(_mm256_testc_si256(bits, ones));
        } else {
            for (uint64_t i = 0; i < live; ++i)
                assert(((unsigned char *)&bits)[i/8] & (1u << (i%8)));
        }
        issued += live;
    }
    return issued;
}

int main(void) {
    uint64_t m, first, end, h[10];
    int level, loop, pc, src, dst, extra, yes, no, start;
    int64_t fault;
    assert(scanf("%" SCNu64 "%d%d%" SCNu64 "%" SCNu64,
                 &m, &level, &loop, &first, &end) == 5);
    assert(2 <= m && m <= MAX_M && 0 <= level && level < 3 && 0 <= loop && loop < 5);
    uint64_t x = (m*m*m) << level;
    assert(first < end && end <= x+1);
    assert(scanf("%d%d%d%d%d%d", &pc, &src, &dst, &extra, &yes, &no) == 6);
    const int ops[5][3] = {{PW,TMP,AUX}, {TMP,PW,-1}, {AUX,TMP,PW}, {TMP,AUX,-1}, {AUX,-1,-1}};
    assert(pc == 19-5*level-loop && yes == pc && no == pc-1);
    assert(src == ops[loop][0] && dst == ops[loop][1] && extra == ops[loop][2]);
    assert(scanf("%d", &start) == 1 && start == pc);
    for (int k = 0; k < 10; ++k) assert(scanf("%" SCNu64, &h[k]) == 1);
    uint64_t initial[10] = {0, m, 1, m, m, m*m, x, 0, 0, 0};
    for (int i = 0; i < loop; ++i) {
        initial[ops[i][0]] -= x;
        for (int j = 1; j < 3; ++j)
            if (ops[i][j] >= 0) initial[ops[i][j]] += x;
    }
    initial[src] -= first;
    if (dst >= 0) initial[dst] += first;
    if (extra >= 0) initial[extra] += first;
    assert(memcmp(initial, h, sizeof initial) == 0);
    assert(scanf("%" SCNd64, &fault) == 1 && fault >= -1);

    /* While the source is live the checked pop is true, so its word
       is 7, 39 or 199 according to the number of pushes. Distinct
       operands allow both pushes to use the same checked immutable
       bits. Only the empty read (word 5) can leave this label. */
    uint64_t budget = end-first;
    uint64_t issued = transfer(h[src] < budget ? h[src] : budget, fault);
    h[src] -= issued;
    if (dst >= 0) h[dst] += issued;
    if (extra >= 0) h[extra] += issued;
    if (issued < budget) {
        assert(!h[src]);
        pc = no;
        ++issued;
    }
    assert(issued == budget);
    printf("%" PRIu64 " %d", issued, pc);
    for (int k = 0; k < 10; ++k) printf(" %" PRIu64, h[k]);
    putchar('\n');
    return 0;
}
