/* Scalar forward differences for the 321-bit inspection price.
   Input and output are degree+1 integers, low limb first, modulo
   2^(64*width). Only the value itself needs to fit as a signed word.
   The caller bounds it and checks all differences at the far endpoint. */
#include <stdint.h>
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
/* Validation failure is an expected rejection (fault-injection tests feed
   mutated inputs hundreds of times per run): exit nonzero instead of
   assert-abort, which floods systemd-coredump with SIGABRT records. */
#undef assert
#define assert(x) do { if (!(x)) { fprintf(stderr, "Assertion failed: %s:%d: %s\n", __FILE__, __LINE__, #x); exit(1); } } while (0)

static inline __attribute__((always_inline))
uint64_t scan(unsigned degree, unsigned width, uint64_t n, uint64_t *row) {
    uint64_t a[7][4], total = 0;
    for (unsigned j = 0; j <= degree; ++j)
        for (unsigned k = 0; k < width; ++k)
            a[j][k] = row[j*width+k];

    for (uint64_t i = 0; i < n; ++i) {
        uint64_t any = 0;
        for (unsigned k = 0; k < width; ++k) {
            any |= a[0][k];
            total += __builtin_popcountll(a[0][k]);
        }
        total += (a[0][width-1] >> 63) * (321-64*width);
        if (!any) total += 2;

        /* Advance left to right so each addend is still at point i. */
        for (unsigned j = 0; j < degree; ++j) {
            uint64_t carry = 0;
            for (unsigned k = 0; k < width; ++k) {
                __uint128_t sum = (__uint128_t)a[j][k] + a[j+1][k] + carry;
                a[j][k] = (uint64_t)sum;
                carry = sum >> 64;
            }
        }
    }
    for (unsigned j = 0; j <= degree; ++j)
        for (unsigned k = 0; k < width; ++k)
            row[j*width+k] = a[j][k];
    return total;
}

/* Specialize the small loops for each table shape. */
uint64_t inspect(unsigned degree, unsigned width, uint64_t n, uint64_t *row) {
    assert(degree <= 6 && width >= 1 && width <= 4 && n <= UINT64_MAX/321);
#define RUN(D) case D: return scan(D, W, n, row)
#define WIDTH(K) case K: { enum { W = K }; switch (degree) { \
    RUN(0); RUN(1); RUN(2); RUN(3); RUN(4); RUN(5); RUN(6); } break; }
    switch (width) {
        WIDTH(1)
        WIDTH(2)
        WIDTH(3)
        WIDTH(4)
    }
    return UINT64_MAX;
}
