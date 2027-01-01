/* Backwards differences modulo 2^256. At b the table contains
   nabla^k p(b) as four little-endian 64-bit words per entry. Subtract in
   order of increasing k, then count p(b-1). Return the popcount of each
   word and its own 128-bit sum. Each sum fits in 96 bits. */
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
#if defined(__x86_64__)
#include <x86intrin.h>
#endif

typedef unsigned __int128 dword;

enum { LIMBS = 4, MAX_DEGREE = 6 };

/* Subtract in the selected width, returning the final borrow. */
static inline __attribute__((always_inline))
unsigned subtract(unsigned width, uint64_t *x, const uint64_t *y) {
    unsigned char borrow = 0;
    for (unsigned i = 0; i < width; ++i) {
#if defined(__x86_64__)
        unsigned long long diff;
        borrow = _subborrow_u64(borrow, x[i], y[i], &diff);
        x[i] = diff;
#else
        dword diff = (dword)x[i] - y[i] - borrow;
        x[i] = (uint64_t)diff;
        borrow = diff >> 127;
#endif
    }
    return borrow;
}

/* A narrow attempt starts with all omitted words zero. Unless a row
   borrows, those words remain zero at every step. On any borrow discard
   the entire attempt without modifying the caller's buffers. The full
   width recurrence always wraps, including for signed differences. */
static inline __attribute__((always_inline))
int run(unsigned d, unsigned width, uint32_t n, uint64_t *table, uint64_t *out) {
    unsigned borrowed = 0;
    uint64_t row[MAX_DEGREE+1][LIMBS];
    uint64_t count[LIMBS] = {0, 0, 0, 0};
    dword sums[LIMBS] = {0, 0, 0, 0};
    for (unsigned j = 0; j <= d; ++j)
        for (unsigned i = 0; i < LIMBS; ++i)
            row[j][i] = table[LIMBS*j+i];
    for (uint32_t i = 0; i < n; ++i) {
        for (unsigned j = 0; j < d; ++j)
            borrowed |= subtract(width, row[j], row[j+1]);
        for (unsigned i = 0; i < width; ++i) {
            count[i] += __builtin_popcountll(row[0][i]);
            sums[i] += row[0][i];
        }
    }
    if (width < LIMBS && borrowed) return 0;
    for (unsigned j = 0; j <= d; ++j)
        for (unsigned i = 0; i < LIMBS; ++i)
            table[LIMBS*j+i] = row[j][i];
    for (unsigned i = 0; i < LIMBS; ++i) {
        out[i] = count[i];
        out[LIMBS+2*i] = (uint64_t)sums[i];
        out[LIMBS+2*i+1] = (uint64_t)(sums[i] >> 64);
    }
    return 1;
}

static inline __attribute__((always_inline))
void scan(unsigned d, uint32_t n, uint64_t *table, uint64_t *out) {
    uint64_t third = 0, fourth = 0;
    for (unsigned j = 0; j <= d; ++j) {
        third |= table[LIMBS*j+2];
        fourth |= table[LIMBS*j+3];
    }
    if (!fourth) {
        if (third) {
            if (run(d, 3, n, table, out)) return;
        } else if (run(d, 2, n, table, out)) return;
    }
    run(d, LIMBS, n, table, out);
}

void low256_sums(unsigned degree, uint32_t n, uint64_t *table, uint64_t *out) {
    assert(degree >= 2 && degree <= MAX_DEGREE);
    switch (degree) {
#define CASE(d) case d: scan(d, n, table, out); break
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
