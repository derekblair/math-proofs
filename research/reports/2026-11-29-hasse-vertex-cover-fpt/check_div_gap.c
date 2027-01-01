/* Check a stable division scan of two zero runs. Each source
   has its own immutable page. Read both pages afresh on every use.
   The two destinations can share the verified zero runs. With
   -fopenmp a single request can distribute full pages across CPUs.
   Leave the height updates and any tail on the calling thread. */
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

enum { LANES = 256, VECTORS = 32, PAGE = LANES*VECTORS };
static volatile __m256i bits[2][VECTORS];

static uint64_t scan(uint64_t n, int tape, int64_t fault) {
    const __m256i zero = _mm256_setzero_si256();
    __m256i a=zero, b=zero, c=zero, d=zero, e=zero, f=zero, g=zero, h=zero;
    uint64_t pages = n/PAGE, p = 0;
    if (fault >= 0) {
        assert((uint64_t)fault < n && (tape == 0 || tape == 1));
        pages = (uint64_t)fault/PAGE;
    }
    for (;;) {
        for (; p < pages; ++p) {
            #pragma GCC unroll 8
            for (int j = 0; j < VECTORS; j += 4) {
#define READ(z,t,k) __asm__ volatile("vpor %1, %0, %0" : "+x"(z) : "m"(bits[t][j+k]))
                READ(a,0,0); READ(b,1,0); READ(c,0,1); READ(d,1,1);
                READ(e,0,2); READ(f,1,2); READ(g,0,3); READ(h,1,3);
#undef READ
            }
        }
        __m256i bad = a|b|c|d|e|f|g|h;
        assert(_mm256_testz_si256(bad, bad));
        if (fault < 0) break;
        /* Change a single bit on the requested reuse, including a short tail. */
        __m256i flip = zero;
        ((unsigned char *)&flip)[fault%LANES/8] = 1u << (fault%8);
        bits[tape][fault%PAGE/LANES] = flip;
        if (p < n/PAGE) ++pages;
        fault = -1;
    }
    uint64_t done = p*PAGE;
    for (int j = 0; done < n; ++j) {
        __m256i bad = bits[0][j] | bits[1][j];
        uint64_t live = n-done < LANES ? n-done : LANES;
        if (live == LANES) {
            assert(_mm256_testz_si256(bad, bad));
        } else {
            for (uint64_t i = 0; i < live; ++i)
                assert(!(((unsigned char *)&bad)[i/8] & (1u << (i%8))));
        }
        done += live;
    }
    return done;
}

static uint64_t transfer(uint64_t n, int tape, int64_t fault) {
    assert((tape == -1 && fault == -1) ||
           ((tape == 0 || tape == 1) && fault >= 0 && (uint64_t)fault < n));
#ifdef _OPENMP
    /* A fault writes shared memory. Join all clean reads before the
       single scan containing that fault, even on a partial last page. */
    const uint64_t block = 65536 * PAGE;
    uint64_t blocks = (fault < 0 ? n : (uint64_t)fault)/block;
    if (blocks > 1) {
        uint64_t done = 0;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:done)
        for (uint64_t i = 0; i < blocks; ++i)
            done += scan(block, -1, -1);
        assert(done == blocks*block);
        if (done == n) return done;
        return done + scan(n-done, tape, fault < 0 ? -1 : fault-(int64_t)done);
    }
#endif
    return scan(n, tape, fault);
}

int main(void) {
    int pc, first, second, out, save, word, tape;
    int64_t fault;
    uint64_t n, height[6], zeros[6];
    assert(scanf("%" SCNu64 "%d%d%d%d%d%d", &n, &pc, &first, &second, &out, &save, &word) == 7);
    /* With zero control bits, comparison and subtraction read
       tapes 1,2 and the two rewinds read 3,4. All four preserve
       control and write two zeros on these inputs. */
    assert(0 <= pc && pc < 4);
    assert(first == (pc % 2 ? 3 : 1) && second == first+1);
    assert(out == 4-first && save == out+1);
    assert(word == (((1*5+1)*5+1)*5+3)*5+3);
    for (int k = 0; k < 6; ++k) {
        assert(scanf("%" SCNu64 "%" SCNu64, &height[k], &zeros[k]) == 2);
        assert(zeros[k] <= height[k] && height[k] < (UINT64_C(1)<<60));
    }
    assert(n && n < zeros[first] && n < zeros[second]);
    assert(scanf("%d%" SCNd64, &tape, &fault) == 2 && fault >= -1);
    uint64_t done = transfer(n, tape, fault);
    assert(done == n);
    for (int j = 0; j < 2; ++j) {
        height[first+j] -= done;
        zeros[first+j] -= done;
        height[out+j] += done;
        zeros[out+j] += done;
    }
    printf("%" PRIu64 " %d %d", done, pc, word);
    for (int k = 0; k < 6; ++k) printf(" %" PRIu64 " %" PRIu64, height[k], zeros[k]);
    putchar('\n');
    return 0;
}
