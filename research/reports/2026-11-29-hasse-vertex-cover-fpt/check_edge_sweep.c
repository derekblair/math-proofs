/* Sweep consecutive packed blocks without padding the polynomial fields.
   Visit low limbs first. Each tile runs all updates in chronological
   order, passing its carry for each addition to the next tile. */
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
#include <gmp.h>
#include <stdint.h>

_Static_assert(GMP_NUMB_BITS == 64 && sizeof(mp_limb_t) == sizeof(uint64_t), "64-bit GMP limbs required");

enum { TILE = 256, PARTS = 15, STEPS = 231, DEGREE = 6 };

void sweep(unsigned degree, unsigned limbs, unsigned parts, unsigned steps,
           mp_limb_t *row, uint64_t *counts) {
    assert(degree <= DEGREE && limbs && limbs <= 65536);
    assert(parts && parts <= PARTS && steps && steps <= STEPS);
    unsigned char carries[PARTS*STEPS*DEGREE] = {0};
    for (unsigned base = 0; base < limbs; base += TILE) {
        unsigned n = limbs-base < TILE ? limbs-base : TILE;
        unsigned index = 0;
        for (unsigned s = 0; s < parts; ++s) {
            for (unsigned i = 0; i < steps; ++i) {
                counts[s] += mpn_popcount(row+base, n);
                for (unsigned k = 0; k < degree; ++k) {
                    mp_limb_t *a = row+base+k*limbs;
                    mp_limb_t carry = mpn_add_n(a, a, a+limbs, n);
                    if (carries[index]) carry += mpn_add_1(a, a, n, 1);
                    assert(carry <= 1);
                    carries[index++] = carry;
                }
            }
        }
        if (base+n == limbs)
            for (unsigned j = 0; j < index; ++j) assert(!carries[j]);
    }
}
