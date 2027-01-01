/* Continue the first zeroWord loop after the mask reader. Each tape
   contains a single fixed bit value. One volatile height change per
   pop or push, one PC dispatch and word comparison per instruction. */
#ifdef NDEBUG
#error "the scalar replay requires assertions"
#endif
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
/* Validation failure is an expected rejection (fault-injection tests feed
   mutated inputs hundreds of times per run): exit nonzero instead of
   assert-abort, which floods systemd-coredump with SIGABRT records. */
#undef assert
#define assert(x) do { if (!(x)) { fprintf(stderr, "Assertion failed: %s:%d: %s\n", __FILE__, __LINE__, #x); exit(1); } } while (0)
#include <inttypes.h>
#include <stdio.h>

enum { PW, BASE, Z, TAPES };
typedef struct { int src, dst, bit, next; } Instruction;

int main(void) {
    uint64_t start[TAPES], steps;
    int pc, expected[2];
    assert(scanf("%" SCNu64 " %d", &steps, &pc) == 2 && pc == 0);
    for (int k = 0; k < TAPES; ++k)
        assert(scanf("%" SCNu64, &start[k]) == 1);
    assert(start[PW] && start[PW] <= (UINT64_C(1)<<60));
    assert(start[BASE] == 1 && start[Z] == 1 && steps <= 2*start[PW]);
    Instruction op[2];
    for (int i = 0; i < 2; ++i) {
        Instruction *p = &op[i];
        assert(scanf("%d%d%d%d%d", &p->src,&p->dst,&p->bit,&p->next,&expected[i]) == 5);
        assert(p->src == (i ? -1 : PW) && p->dst == (i ? Z : BASE));
        assert(p->bit == 1-i && p->next == 1-i);
    }
    volatile uint64_t height[TAPES] = {start[PW], start[BASE], start[Z]};
    for (uint64_t i = 0; i < steps; ++i) {
        const Instruction p = op[pc];
        int word = 1;
        if (p.src >= 0) {
            uint64_t live = height[p.src];
            assert(live);
            height[p.src] = live-1;
            word = 5*word+2;  /* A true mark on PW. */
        }
        height[p.dst] += 1;
        word = 5*word+3+p.bit;
        assert(word == expected[i & 1]);
        pc = p.next;
    }
    printf("%" PRIu64 " %d", steps, pc);
    for (int k = 0; k < TAPES; ++k) printf(" %" PRIu64, height[k]);
    putchar('\n');
    return 0;
}
