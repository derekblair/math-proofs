"""Compare exact dot and table clocks with the parsed Boolean stack code.

Every column of each core size below four is tested, including the last
column omitted by the grid. Vary the input words and multiplicity prefixes
independently. The dot program uses modular arithmetic at the given width.
"""
import check_flow as flow
from check_grid_setup import tables_ticks
from check_interpolation import entries
from check_segments import unary_list, word
from check_unit_clock import dot
from check_unit_replay import BankMachine, definitions


def run(program, h, W, p, t, m, xs):
    D, B = entries(h)
    assert 0 <= p < len(D[0]) and len(m) == len(xs) <= len(D)

    def bits(x):
        return word(W, x % (1 << W))

    start = dict(pw=[True]*W, core=[True]*h, z=bits(t), work4=unary_list(m),
                 work10=[True]*len(m), work11=[True]*p,
                 work25=[b for x in (*xs, -1, 23) for b in bits(x)],
                 work24=bits(-5), work20=bits(9), work22=[False, True])
    start = {k: v for k, v in start.items() if v}
    machine = BankMachine([], 1000000)
    machine.stacks.update({k: v[::-1] for k, v in start.items()})
    machine.run(program)
    value = sum(m[k]*(D[k][p] + t*B[k][p])*x for k, x in enumerate(xs))
    assert machine.contents() == dict(start, a=bits(value))
    assert machine.clock == dot(h, W, m, p)
    return machine.clock


def check():
    defs, ports = definitions()
    program = flow.program("program", local_defs=defs, constants=ports)
    count = 0
    for h in range(4):
        M = 2*h+2
        for W in (3, 7, 13):
            for p in range(h+(h+1)**2):
                for m in [tuple(k % 4 for k in range(M)), tuple(1+k % 3 for k in reversed(range(M)))]:
                    a = run(program, h, W, p, 0, m, [0]*M)
                    b = run(program, h, W, p, 5, m, [k*(-1)**k for k in range(M)])
                    assert a == b
                    count += 2
    assert run(program, 0, 7, 0, 2, (2, 1), (3, -4)) == 3087
    assert run(program, 1, 7, 1, 3, (1, 1, 2, 1), (-2, 4, 1, -1)) == 7476
    assert [tables_ticks(h, w) for h, w in [(0, 4), (1, 8), (2, 8)]] == [33, 20303, 139314]
    print(f"Matched {count+2} dot clocks, result words and restored stacks.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
