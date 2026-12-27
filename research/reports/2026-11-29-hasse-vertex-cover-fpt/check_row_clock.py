"""Compare individual equation flows with the Python timing formulas.

Start at the decoder, then separately run the arithmetic on the expected
decoded store. Use arbitrary bank entries, signed targets and very short
words so the answers can wrap. No determinant or division is required.
"""
from check_interpolation import entries
from check_segments import unary_list, word
from check_successor_clock import addresses, decode, length, ordinary, ordinary_matrix, right
from check_successor_replay import LevelMachine, program


def run(name, source, result):
    machine = LevelMachine([], 10**8)
    machine.stacks.update({k: v[::-1] for k, v in source.items()})
    machine.run(program(name))
    assert machine.contents() == {k: v for k, v in result.items() if v}, (name, source)
    return machine.clock


def trial(M, r, W):
    h, t = 1, 3
    m = (2, 1, 4)[:M]
    targets = (0, -1, 4)[:r]
    cols, rows = addresses(M, r)
    old = {col: i-4 for i, col in enumerate(cols)}
    D, B = entries(h)
    active = [D[k][r] + t*B[k][r] for k in range(M)]
    A = ordinary_matrix(h, m, r, t)

    def enc(x):
        return word(W, x % (1 << W))

    def pack(xs):
        return [bit for x in xs for bit in enc(x)]

    # Keep older records, parked digits and a prior flag live throughout.
    base = dict(work10=[True]*M, work11=[True]*r, work19=unary_list([2]),
                work52=[False, True], work4=unary_list(m), work25=pack(list(old.values())+[2, 0]),
                core=[True]*h, pw=[True]*W, z=enc(t), work0=pack(reversed(targets)),
                work41=[False, True], work42=[True, True, False])
    levels = (0, 1, 3)
    for q, (a, tag) in enumerate(rows):
        row = dict(base, work44=[True]*q)
        decoded = dict(row, work54=unary_list(a), work55=[True]*tag)
        dot = sum(m[k]*active[k]*old[a, k] for k in range(M))
        load = run("readRight", row, dict(decoded, a=enc(dot)))
        for level in levels:
            if tag < M:
                value = dot + (level+1)*active[tag]*old[a, tag]
            else:
                j = tag-M
                value = dot*(targets[j]-a[j])
            clock = run("scaledWord", dict(decoded, a=enc(dot), work37=[True]*level),
                        dict(row, a=enc(value), work37=[True]*level))
            assert clock + load == decode(M, r, q, True) + right(h, W, m, level, a, tag)
            if level == 0:
                initial = clock
            else:
                assert clock == initial + level*(9*W+11)*(tag < M)
        for p, (b, k) in enumerate(cols):
            source = dict(row, work40=[True]*p)
            both = dict(decoded, work40=[True]*p, work57=unary_list(b), work58=[True]*k)
            load = run("readBoth", source, both)
            assert load == decode(M, r, p, False) + 2*length(b)+2 + k+1 + decode(M, r, q, True)
            clock = run("ordinaryWord", both, dict(source, a=enc(A[q][p])))
            assert clock == ordinary(h, W, m, a, tag, b, k)
    return len(rows)*len(cols), len(rows)*len(levels)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    shapes = ((1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 2), (3, 1))
    counts = [trial(M, r, W) for M, r in shapes for W in (1, 5)]
    cells, rhs = map(sum, zip(*counts))
    print(f"Matched {cells} ordinary entries and {rhs} right sides, including level increments.")
