"""Compare the writer clocks with parsed stack flows on small synthetic banks.

Start at a digit comparison, a paired record with live suffixes, and the
whole producer. The producer stops before the first determinant. LevelMachine
interprets the arithmetic primitives separately. No solved bank, divisibility
or exact fit of intermediate words is assumed.
"""

from collections import Counter
from itertools import product

from check_flow import Cutoff
from check_interpolation import entries
from check_lagrange import reader
from check_segments import unary_list, word
from check_successor_clock import (addresses, basis, bumped, decode, length, mark,
                                   match, ordinary, ordinary_matrix, park, right,
                                   table_times)
from check_successor_replay import LevelMachine, program
from check_unit_clock import cost, offsets


def run(tree, before, after, ticks, context):
    """Check the full store, including empty scratch and unrelated stacks."""
    machine = LevelMachine([], ticks + 1)
    machine.stacks.update({k: v[::-1] for k, v in before.items()})
    try:
        machine.run(tree)
    except Cutoff as exc:
        raise AssertionError((context, "exceeded predicted ticks", ticks)) from exc
    assert machine.clock == ticks, (context, machine.clock, ticks)
    expected = {k: v for k, v in after.items() if v}
    actual = machine.contents()
    if actual != expected:
        changed = {k for k in actual.keys() | expected.keys() if actual.get(k) != expected.get(k)}
        raise AssertionError((context, "incorrect final stacks", sorted(changed)))


def comparisons():
    n = 0
    for M, r in product(range(1, 4), range(4)):
        for a, b, j in product(basis(M-1, r), basis(M, r), [None, *range(r)]):
            before = dict(work57=unary_list(b), work54=unary_list(a),
                          work52=[False, True], work11=[True]*(j or 0))
            expected = (a if j is None else bumped(a, j)) == b
            after = dict(before, work52=[expected, *before["work52"]])
            run(program("directMatch" if j is None else "shiftMatch"),
                before, after, match(a, b, j), ("compare", a, b, j))
            n += 1
    return n


def right_sides(h, m, targets, t, level, bank, rows):
    """FrameSolve.scaled from the untruncated integers in address order."""
    M, r = len(m), len(targets)
    D, B = entries(h)
    active = [D[k][r] + t*B[k][r] for k in range(M)]
    for a, tag in rows:
        total = sum(m[k]*active[k]*bank[a, k] for k in range(M))
        if tag < M:
            yield total + (level+1)*active[tag]*bank[a, tag]
        else:
            j = tag-M
            yield total*(targets[j]-a[j])


def trial(stats, h, W, m, targets, level, t, seed):
    M, r = len(m), len(targets)
    cols, rows = addresses(M, r)
    N = len(cols)

    def bits(x):
        return word(W, x % (1 << W))

    def pack(xs):
        return [b for x in xs for b in bits(x)]

    # Keep a caller tuple, a partial successor bank and older records live.
    bank = {col: (-1)**i * (seed+i) for i, col in enumerate(cols)}
    base = dict(core=[True]*h, z=bits(t), pw=[True]*W, work4=unary_list(m),
                work10=[True]*M, work11=[True]*r, work37=[True]*level,
                work0=pack(reversed(targets)), work19=unary_list([1, 0]),
                work20=pack([3, -1]), work24=pack([-2]), work26=pack([5, 1]),
                work25=pack([*bank.values(), 1, -3]))
    A = ordinary_matrix(h, m, r, t)
    rhs = list(right_sides(h, m, targets, t, level, bank, rows))
    if M == r == 2:
        assert len(basis(M-1, r)) < M**r and len(basis(M, r)) < (M+1)**r
        assert any(abs(x) >= 1 << W for row in A for x in row)
        assert any(abs(x) >= 1 << W for x in rhs)
    rhs_ticks = []
    ordinary_ticks = {}
    for q, (a, tag) in enumerate(rows):
        row = decode(M, r, q, True)
        rhs_ticks.append(row + right(h, W, m, level, a, tag))
        for p, (b, k) in enumerate(cols):
            col = decode(M, r, p, False) + 2*length(b)+2+k+1
            ordinary_ticks[p, q] = col + row + ordinary(h, W, m, a, tag, b, k)

    # Extract only produce pairedFlow, without executing either determinant.
    assert reader["body"]("PairedRun", "pairedCell")[1] == (
        ".seq (.seq (produce pairedFlow) finish) finishCell")
    producer = program("pairedCell")[1][1]
    predicted = list(table_times(h, W, m, r, level))
    assert len(predicted) == N
    for x, (b, k) in enumerate(cols):
        context = (h, W, m, targets, level, t, seed, x)
        start = dict(base, work3=unary_list(b), work34=[True]*k)
        measure = park(b) + offsets(M, r)[1] + len(basis(M, r))*(2*M+2)
        ticks = measure + 2*N+2 + cost("buildCost", N, N, 0) + N+1
        first, second = [], []
        # The two nested counters descend. Each step prepends both words.
        for p, q in product(reversed(range(N)), repeat=2):
            left, right_word = bits(A[q][p]), bits(rhs[q] if p == x else A[q][p])
            pair = park(b) + ordinary_ticks[p, q] + mark(M, x, b, k, p) + 1 + 2*W+2
            pair += park(b) + rhs_ticks[q] + 2*W+2 if p == x else 3*W+3
            before = dict(start, work40=[True]*p, work44=[True]*q,
                          work43=[True]*(N-p), work45=[True]*(N-q),
                          work41=first, work42=second)
            first, second = left + first, right_word + second
            run(program("pairedFlow"), before, dict(before, work41=first, work42=second), pair,
                ("pairedFlow", context, p, q))
            kind = "CE" if rows[q][1] < M else "PC"
            stats[kind + (" hit" if p == x else " miss")] += 1
            ticks += pair
        assert ticks == predicted[x], (context, ticks, predicted[x])
        run(producer, start, dict(start, work40=[True]*N, work41=first, work42=second), ticks,
            ("produce", context))
        stats["producers"] += 1
    return predicted


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    totals = Counter()
    totals["comparisons"] = comparisons()
    trial(totals, 1, 5, (1,), (), 0, 2, 1)
    trial(totals, 1, 6, (2, 1), (), 1, 3, 7)
    trial(totals, 1, 7, (2,), (0, -1), 2, 3, 4)
    # Change the data, then the level alone. Only CE right sides pay
    # for an additional round of the unary level conversion.
    a = trial(totals, 1, 5, (1, 3), (1,), 0, 2, 2)
    b = trial(totals, 1, 5, (1, 3), (-3,), 0, 6, -4)
    c = trial(totals, 1, 5, (1, 3), (-3,), 1, 6, -4)
    assert a == b
    ce_rows = 2*len(basis(1, 1))
    assert all(y-x == ce_rows*(9*5+11) for x, y in zip(b, c, strict=True))
    # Both address sweeps reject tuples. Four-bit words force wrapping.
    trial(totals, 2, 4, (1, 2), (0, 2), 1, 3, 3)
    print("Writer clocks and stores matched", dict(totals))
