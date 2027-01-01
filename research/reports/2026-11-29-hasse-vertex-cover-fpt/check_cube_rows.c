/* Each bit position is a separate cube row starting at a calculated
   boundary. One volatile vector access reads one actual cell per row.
   The two stacks b and tmp grow from opposite ends of the same array.
   The other eight stacks consist entirely of true bits. */
#ifdef NDEBUG
#error "cube replay requires assertions"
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

enum { B = 3, D = 5, PW = 6, SAVE = 7, TMP = 8, LANES = 256, MAX_M = 66283 };
static volatile __m256i cells[MAX_M];

typedef struct { int pc, src, dst, extra, yes, no; } Instruction;

static Instruction read_op(void) {
    Instruction op;
    assert(scanf("%d%d%d%d%d%d", &op.pc, &op.src, &op.dst, &op.extra,
                 &op.yes, &op.no) == 6);
    assert(op.pc >= 0 && op.no >= 0);
    return op;
}

static void boundary(const uint64_t h[10], uint64_t m, uint64_t row) {
    const uint64_t want[10] = {0, m, 1, m, m, m*m-row, m*row, row, 0, 0};
    assert(memcmp(h, want, sizeof want) == 0);
}

int main(void) {
    uint64_t m, first, end, h[10], issued = 0;
    int pc, fault;
    assert(scanf("%" SCNu64 "%" SCNu64 "%" SCNu64, &m, &first, &end) == 3);
    assert(m <= MAX_M && first < end && end <= m*m);
    Instruction test = read_op(), copy = read_op(), restore = read_op();
    assert(test.src == D && test.dst == SAVE && test.extra == -1);
    assert(copy.src == B && copy.dst == TMP && copy.extra == PW);
    assert(restore.src == TMP && restore.dst == B && restore.extra == -1);
    assert(test.yes == copy.pc && copy.yes == copy.pc && copy.no == restore.pc);
    assert(restore.yes == restore.pc && restore.no == test.pc);
    /* unary_labels numbers the continuation before the two inner loops. */
    assert(test.no == restore.pc-1 && restore.pc == copy.pc-1 && copy.pc == test.pc-1);
    assert(scanf("%d", &pc) == 1 && pc == test.pc);
    for (int k = 0; k < 10; ++k) assert(scanf("%" SCNu64, &h[k]) == 1);
    boundary(h, m, first);
    assert(scanf("%d", &fault) == 1 && fault >= -1 && fault < LANES);

    const __m256i ones = _mm256_set1_epi32(-1);
    for (uint64_t i = 0; i < m; ++i) cells[i] = ones;
    if (fault >= 0) {
        __m256i flip = _mm256_setzero_si256();
        ((unsigned char *)&flip)[fault/8] = 1u << (fault%8);
        cells[m/2] = _mm256_xor_si256(cells[m/2], flip);
    }

    for (uint64_t j = first; j < end; j += LANES) {
        uint64_t lanes = end-j < LANES ? end-j : LANES;
        uint64_t rows[LANES][10];
        assert(pc == test.pc);
        for (uint64_t k = 0; k < lanes; ++k) {
            memcpy(rows[k], h, sizeof h);
            rows[k][D] -= k;
            rows[k][PW] += m*k;
            rows[k][SAVE] += k;
            boundary(rows[k], m, j+k);
            assert(rows[k][D] > 0);
            --rows[k][D];
            ++rows[k][SAVE];
        }
        pc = test.yes;
        uint64_t ticks = 1, b = h[B], tmp = h[TMP], written = 0;
        /* With these operands, a true pop gives word 199 on copy and
           39 on restore. Test all bits on both trips, including padding.
           The self jumps keep pc fixed until the empty read (word 5). */
        assert(pc == copy.pc);
        while (b) {
            __m256i bits = cells[--b];
            assert(_mm256_testc_si256(bits, ones));
            cells[m-1-tmp] = bits;
            ++tmp;
            ++written;
            ++ticks;
        }
        pc = copy.no;
        ++ticks;
        assert(pc == restore.pc && tmp == m && written == m);
        while (tmp) {
            __m256i bits = cells[m-tmp];
            assert(_mm256_testc_si256(bits, ones));
            --tmp;
            cells[b++] = bits;
            ++ticks;
        }
        pc = restore.no;
        ++ticks;
        assert(pc == test.pc && ticks == 2*m+3);
        for (uint64_t k = 0; k < lanes; ++k) {
            rows[k][B] = b;
            rows[k][TMP] = tmp;
            rows[k][PW] += written;
            boundary(rows[k], m, j+k+1);
        }
        memcpy(h, rows[lanes-1], sizeof h);
        issued += ticks*lanes;
    }
    printf("%" PRIu64 " %d", issued, pc);
    for (int k = 0; k < 10; ++k) printf(" %" PRIu64, h[k]);
    putchar('\n');
    return 0;
}
