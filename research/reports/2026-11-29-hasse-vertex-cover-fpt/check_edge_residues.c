/* Sum the low 24 bits of polynomial values by residue class modulo 4096.
   Compile as a shared library. Call prepare once before using the table. */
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

enum { HALF = 12, BASE = 1 << HALF, MASK = BASE-1 };
static uint16_t prefix[BASE][BASE];
static unsigned period[BASE];
static unsigned ready;

/* Each orbit starts at its least element. Include one extra unit at every
   step so the prefixes are strictly increasing, even at the value zero. */
void prepare(void) {
    for (unsigned v = 0; v < BASE; ++v) {
        unsigned g = v ? v & (0u-v) : BASE;
        period[v] = BASE/g;
        for (unsigned a = 0; a < g; ++a) {
            unsigned x = a, sum = 0;
            for (unsigned i = 0; i < period[v]; ++i) {
                prefix[v][x] = sum;
                sum += 1 + __builtin_popcount(x);
                x = (x+v) & MASK;
            }
            assert(x == a && sum <= BASE*(1+HALF) && sum <= UINT16_MAX);
        }
    }
    ready = 1;
}

/* Sum popcounts of (b + i*v) mod BASE for 0 <= i < n. The remaining
   incomplete orbit wraps once exactly when the final prefix is smaller. */
uint64_t upper_count(unsigned b, unsigned v, uint32_t n) {
    assert(ready && b < BASE && v < BASE);
    unsigned last = ((b % (BASE/period[v])) - v) & MASK;
    unsigned cycle = prefix[v][last] + 1 + __builtin_popcount(last);
    int delta = (int)prefix[v][(b+n*v) & MASK] - prefix[v][b];
    uint64_t total = (uint64_t)cycle * ((uint64_t)(n/period[v]) + (delta < 0));
    if (delta < 0) assert(total >= (unsigned)(-delta));
    total += delta;
    assert(n <= total && total <= (uint64_t)n*(1+HALF));
    return total-n;
}

/* Coefficients are reduced modulo 2^24. Unsigned 32-bit wrap preserves
   the low 24 bits of Horner's rule and the low 12 bits of its derivative.
   Emit three sums per slice: low byte, low 12 bits, next 12 bits. */
void residues(const uint32_t *p, unsigned degree, const uint32_t *cuts,
              unsigned slices, uint64_t *out) {
    assert(ready && degree <= 6 && slices > 0 && slices <= 65536);
    for (unsigned j = 0; j < slices; ++j) {
        assert(cuts[j] <= cuts[j+1]);
        out[3*j] = out[3*j+1] = out[3*j+2] = 0;
    }
    for (unsigned r = 0; r < BASE && r < cuts[slices]-cuts[0]; ++r) {
        uint64_t t = cuts[0]+r;
        uint32_t x = p[degree], v = 0;
        for (unsigned k = degree; k > 0; --k) {
            v = v*(uint32_t)t + x;
            x = x*(uint32_t)t + p[k-1];
        }
        v &= MASK;
        unsigned b = (x >> HALF) & MASK;
        for (unsigned j = 0; j < slices; ++j) {
            assert(cuts[j] <= t && t < (uint64_t)cuts[j]+BASE);
            if (t >= cuts[j+1]) continue;
            uint32_t n = (cuts[j+1]-1-t)/BASE+1;
            out[3*j] += (uint64_t)n*__builtin_popcount(x & 255);
            out[3*j+1] += (uint64_t)n*__builtin_popcount(x & MASK);
            out[3*j+2] += upper_count(b, v, n);
            t += (uint64_t)n*BASE;
            b = (b+n*v) & MASK;
        }
    }
}
