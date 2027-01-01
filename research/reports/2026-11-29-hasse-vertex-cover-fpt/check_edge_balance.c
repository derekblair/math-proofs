/* Count low bits directly on eight interleaved progressions. Lane r
   starts at a+r and adds eight to the argument after every step.
   All differences wrap modulo 2^32, independently in each lane. */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
/* Validation failure is an expected rejection (fault-injection tests feed
   mutated inputs hundreds of times per run): exit nonzero instead of
   assert-abort, which floods systemd-coredump with SIGABRT records. */
#undef assert
#define assert(x) do { if (!(x)) { fprintf(stderr, "Assertion failed: %s:%d: %s\n", __FILE__, __LINE__, #x); exit(1); } } while (0)
#include <immintrin.h>
#include <stdint.h>

#ifdef NDEBUG
#error "enable assertions"
#endif

static inline __m256i popcounts(__m256i x) {
    const __m256i nibble = _mm256_set1_epi8(15);
    const __m256i lookup = _mm256_setr_epi8(
        0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4,
        0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4);
    __m256i lo = _mm256_shuffle_epi8(lookup, _mm256_and_si256(x, nibble));
    __m256i hi = _mm256_shuffle_epi8(lookup, _mm256_and_si256(_mm256_srli_epi16(x, 4), nibble));
    __m256i bytes = _mm256_add_epi8(lo, hi);
    __m256i pairs = _mm256_maddubs_epi16(bytes, _mm256_set1_epi8(1));
    return _mm256_madd_epi16(pairs, _mm256_set1_epi16(1));
}

/* Include the value at the left edge and check the table at the
   excluded right edge in the caller. Each block gets eight totals. */
void balance(unsigned length, unsigned blocks, const uint32_t *masks,
             uint32_t *table, uint32_t *out) {
    assert(length > 0 && length <= UINT32_MAX/32 && blocks > 0 && blocks <= 7);
    __m256i mask = _mm256_loadu_si256((const __m256i *)masks);
    __m256i row[7];
    for (unsigned j = 0; j <= 6; ++j)
        row[j] = _mm256_loadu_si256((const __m256i *)(table+8*j));
    for (unsigned b = 0; b < blocks; ++b) {
        __m256i total = _mm256_setzero_si256();
        for (unsigned i = 0; i < length; ++i) {
            total = _mm256_add_epi32(total, popcounts(_mm256_and_si256(mask, row[0])));
            for (unsigned j = 0; j < 6; ++j)
                row[j] = _mm256_add_epi32(row[j], row[j+1]);
        }
        _mm256_storeu_si256((__m256i *)(out+8*b), total);
    }
    for (unsigned j = 0; j <= 6; ++j)
        _mm256_storeu_si256((__m256i *)(table+8*j), row[j]);
}

/* Walk consecutive arguments, counting only the upper parts in the
   prefix. Count entire values after the cut. Four little-endian limbs
   suffice for the positive jobs. Higher differences may wrap. */
void remaining(unsigned degree, uint32_t cut, uint32_t length,
               const uint32_t *drop, uint64_t *table, uint64_t *out) {
    assert(degree <= 6 && cut <= length && cut % 8 == 0);
    uint64_t row[7][4] = {0}, totals[9] = {0};
    for (unsigned r = 0; r < 8; ++r) assert(drop[r] < 64);
    for (unsigned j = 0; j <= degree; ++j)
        for (unsigned k = 0; k < 4; ++k)
            row[j][k] = table[4*j+k];
    for (uint32_t i = 0; i < length; ++i) {
        unsigned r = i < cut ? i % 8 : 8;
        unsigned skip = r < 8 ? drop[r] : 0;
        totals[r] += __builtin_popcountll(row[0][0] >> skip)
                   + __builtin_popcountll(row[0][1])
                   + __builtin_popcountll(row[0][2])
                   + __builtin_popcountll(row[0][3]);
        for (unsigned j = 0; j < degree; ++j) {
            uint64_t carry = 0;
            for (unsigned k = 0; k < 4; ++k) {
                __uint128_t s = (__uint128_t)row[j][k] + row[j+1][k] + carry;
                row[j][k] = (uint64_t)s;
                carry = s >> 64;
            }
        }
    }
    for (unsigned j = 0; j <= degree; ++j)
        for (unsigned k = 0; k < 4; ++k)
            table[4*j+k] = row[j][k];
    for (unsigned r = 0; r < 9; ++r) out[r] = totals[r];
}
