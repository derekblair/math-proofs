/* Backwards differences modulo 2^128. At b the table contains
   nabla^k p(b). Subtract in order of increasing k, then count p(b-1).
   Return both half-word popcounts and the sum of bits 96..127 as words. */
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

typedef __uint128_t word;

static inline __attribute__((always_inline))
void run(unsigned d, uint32_t n, uint64_t *table, uint64_t *out) {
    word row[7];
    uint64_t low = 0, high = 0, tops = 0;
    for (unsigned j = 0; j <= d; ++j)
        row[j] = ((word)table[2*j+1] << 64) | table[2*j];
    for (uint32_t i = 0; i < n; ++i) {
        for (unsigned j = 0; j < d; ++j)
            row[j] -= row[j+1];
        low += __builtin_popcountll((uint64_t)row[0]);
        high += __builtin_popcountll((uint64_t)(row[0] >> 64));
        tops += (uint64_t)(row[0] >> 96);
    }
    for (unsigned j = 0; j <= d; ++j) {
        table[2*j] = (uint64_t)row[j];
        table[2*j+1] = (uint64_t)(row[j] >> 64);
    }
    out[0] = low;
    out[1] = high;
    out[2] = tops;
}

void low128(unsigned degree, uint32_t n, uint64_t *table, uint64_t *out) {
    assert(degree >= 2 && degree <= 6);
    switch (degree) {
#define CASE(d) case d: run(d, n, table, out); break
        CASE(2); CASE(3); CASE(4); CASE(5); CASE(6);
#undef CASE
    }
}
