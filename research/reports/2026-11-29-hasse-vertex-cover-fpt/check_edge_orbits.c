/* Low thirty bits on [0, 1848 * 32768). Compile as a shared library
   with -O3 -mpopcnt -fPIC -shared. Storage is reused across the two
   calls to prepare_orbits. Prepare once before reading each half. */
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
#include <stdint.h>

enum { HALF = 15, B = 1 << HALF, MASK = B-1, RUN = 1848, ROWS = B/4 };
static uint16_t sums[ROWS][B];
static unsigned start = B;

/* For a fixed stride v, slide the RUN-term window by one position along
   each orbit. The orbit starting at a < gcd(v,B) has the same high bits
   as the one starting at zero, with constant low bits from a. */
void prepare_orbits(unsigned first) {
    assert(first == 0 || first == ROWS);
    for (unsigned v = first; v < first+ROWS; ++v) {
        unsigned base = 0, g = v ? v & (0u-v) : B;
        for (unsigned i = 0; i < RUN; ++i)
            base += __builtin_popcount((i*v) & MASK);
        for (unsigned a = 0; a < g; ++a) {
            unsigned init = base + RUN*__builtin_popcount(a), sum = init;
            unsigned x = a;
            do {
                assert(sum <= HALF*RUN && sum <= UINT16_MAX);
                sums[v-first][x] = sum;
                sum -= __builtin_popcount(x);
                sum += __builtin_popcount((x+RUN*v) & MASK);
                x = (x+v) & MASK;
            } while (x != a);
            assert(sum == init);
        }
    }
    start = first;
}

/* p(r + j B) = p(r) + j B p'(r) modulo B^2. Unsigned wrap preserves
   the required bits. Reverse any stride above B/2. Handle B/2 directly
   as alternating values. The two partial calls together visit B classes. */
void count_orbits(const uint32_t *p, unsigned degree, uint64_t *out) {
    assert(start < B && degree <= 6);
    uint64_t seen = 0, low = 0, high = 0;
    for (uint32_t r = 0; r < B; ++r) {
        uint32_t x = p[degree], v = 0;
        for (unsigned k = degree; k > 0; --k) {
            v = v*r+x;
            x = x*r+p[k-1];
        }
        v &= MASK;
        unsigned y = (x >> HALF) & MASK;
        if (v > B/2) {
            y = (y+(RUN-1)*v) & MASK;
            v = B-v;
        }
        if (v == B/2) {
            if (start) continue;
            high += (RUN/2)*(__builtin_popcount(y)+__builtin_popcount(y ^ (B/2)));
        } else {
            if (v < start || v >= start+ROWS) continue;
            high += sums[v-start][y];
        }
        low += RUN*__builtin_popcount(x & MASK);
        ++seen;
    }
    out[0] = seen;
    out[1] = low;
    out[2] = high;
}
