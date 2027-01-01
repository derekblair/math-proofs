/* Backwards differences modulo 2^256. At b the table contains
   nabla^k p(b) as four little-endian 64-bit words per entry. Subtract in
   order of increasing k, then count p(b-1). Return the popcount of each
   word and its own 128-bit sum. Each sum fits in 96 bits. */
#ifdef NDEBUG
#error "enable assertions"
#endif
#include <assert.h>
#include <stdint.h>

typedef unsigned __int128 dword;

enum { LIMBS = 4, MAX_DEGREE = 6 };

/* x -= y in place. A negative difference wraps in 2^128 words and
   leaves bit 127 set, which is the borrow out of the low word. */
static inline __attribute__((always_inline))
void subtract(uint64_t *x, const uint64_t *y) {
    dword t = 0;
    for (unsigned i = 0; i < LIMBS; ++i) {
        t = (dword)x[i]-y[i]-(uint64_t)(t >> 127);
        x[i] = (uint64_t)t;
    }
}

static inline __attribute__((always_inline))
void run(unsigned d, uint32_t n, uint64_t *table, uint64_t *out) {
    uint64_t row[MAX_DEGREE+1][LIMBS];
    uint64_t count[LIMBS] = {0, 0, 0, 0};
    dword sums[LIMBS] = {0, 0, 0, 0};
    for (unsigned j = 0; j <= d; ++j)
        for (unsigned i = 0; i < LIMBS; ++i)
            row[j][i] = table[LIMBS*j+i];
    for (uint32_t i = 0; i < n; ++i) {
        for (unsigned j = 0; j < d; ++j)
            subtract(row[j], row[j+1]);
        for (unsigned i = 0; i < LIMBS; ++i) {
            count[i] += __builtin_popcountll(row[0][i]);
            sums[i] += row[0][i];
        }
    }
    for (unsigned j = 0; j <= d; ++j)
        for (unsigned i = 0; i < LIMBS; ++i)
            table[LIMBS*j+i] = row[j][i];
    for (unsigned i = 0; i < LIMBS; ++i) {
        out[i] = count[i];
        out[LIMBS+2*i] = (uint64_t)sums[i];
        out[LIMBS+2*i+1] = (uint64_t)(sums[i] >> 64);
    }
}

void low256_sums(unsigned degree, uint32_t n, uint64_t *table, uint64_t *out) {
    assert(degree >= 2 && degree <= MAX_DEGREE);
    switch (degree) {
#define CASE(d) case d: run(d, n, table, out); break
        CASE(2); CASE(3); CASE(4); CASE(5); CASE(6);
#undef CASE
    }
}

/* Preserve the six-word output used by earlier callers. */
void low256(unsigned degree, uint32_t n, uint64_t *table, uint64_t *out) {
    uint64_t full[3*LIMBS];
    low256_sums(degree, n, table, full);
    for (unsigned i = 0; i < LIMBS; ++i) out[i] = full[i];
    out[LIMBS] = full[3*LIMBS-2];
    out[LIMBS+1] = full[3*LIMBS-1];
}
