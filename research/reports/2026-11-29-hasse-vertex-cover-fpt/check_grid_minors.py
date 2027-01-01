"""Transition model for Minor.minors on one M by c table.

Group all binary odometer words by the two selection counts. The base
charge excludes the one-bit drains and failure pushes in Minor.check.
The separate correction counts every orientation of each augmented test.
Grid.gridRound also drains the resulting failure count after this sweep.
"""
from functools import lru_cache
from itertools import combinations, product
from math import comb

import check_flow as flow
from check_grid_det import DetMachine, check_base, popcount, register
from check_lagrange import cost, reader


def transfer(xs):
    return sum(2*x+4 for x in xs) + 1


def build_ticks(bases, rows, W):
    """Each entry uses two peeks, a read at base+row and a row transfer."""
    w = W+1
    ticks = 1 + transfer(bases)
    for b in bases:
        ticks += 1 + 1 + transfer(rows) + (2*b+3)
        for q in rows:
            read = 3*(b+q+1)*(w+1)+w+2
            ticks += 1 + (2*b+3) + (2*q+3) + read + (2*q+3)
    return ticks


def tests_base(bases, rows, free, W):
    """Count the raw test once, then one augmentation per free row."""
    n = len(rows)
    ticks = 1
    if n:
        ticks += build_ticks(bases, rows, W) + (2*n+2) + check_base(n, W)
    ticks += 1 + transfer(free)
    ones = (n+1)*(3*(W+1)+4) + 2*n+2
    for k in free:
        ticks += (1 + 1 + (2*k+3) + ones + build_ticks(bases, rows+(k,), W)
                  + (2*n+2) + 1 + check_base(n+1, W) + (k+1) + (2*k+3))
    return ticks


def round_base(M, c, W, cols, rows):
    bases = tuple(p*M for p in cols)
    free = tuple(q for q in range(M) if q not in rows)
    i, j = len(cols), len(rows)
    # Unselected digits cost 2M+6 (column) and 2q+8 (row).
    # Selecting them adds 2b+6 and 3 respectively. Each times loop also
    # tests and restores its counter. The last transfer restores D.
    split = (2*c+2 + c*(2*M+6) + 2*sum(bases)+6*i + (c*M+1)
             + 2*M+2 + M*(M-1)+8*M+3*j + (M+1) + 2*(i+j)+4*(c+M)+1)
    clear = sum(bases)+i+1 + M*(M-1)//2+M+2 + (i+1) + (j+1)
    tests = tests_base(bases, rows, free, W) if i == j else 0
    return split + (3*min(i, j)+3) + 1 + tests + clear


@lru_cache(None)
def minors_base(M, c, W):
    """For fixed selection sizes, every position-dependent charge is
    affine in the two sums of indices. This includes the extra row used
    once per free index. Reflection pairs subsets with complementary
    sums, so the first and last subsets give the exact mean.
    """
    d = M+c
    start = 1 + (2*c+2) + (2*M+2) + (2*d+2) + (6*d+1)
    # Running test and decrement cost 4 plus 8 per leading zero.
    # The zero word sets the stop flag, then one last test clears it.
    sweep = 4*2**d + 8*(2**d-1) + 2
    clear = (2*d+1) + 2 + (d+1)
    total = start + sweep + clear
    for i, j in product(range(c+1), range(M+1)):
        lo = round_base(M, c, W, tuple(range(i)), tuple(range(j)))
        hi = round_base(M, c, W, tuple(range(c-i, c)), tuple(range(M-j, M)))
        twice = (lo+hi)*comb(c, i)*comb(M, j)
        assert twice % 2 == 0
        total += twice//2
    return total


def oriented_minors(M, c, P):
    """Yield (rows, columns, determinant) once per visit on table P.

    The appended column of ones and the extra row are both *last*.
    Moving either changes some signs, which affects the one-bit count.
    The empty selection gives M one-by-one augmented determinants.
    Group masks by size, preserving every visit's matrix orientation.
    """
    @lru_cache(None)
    def det(rows, cols):
        if not rows:
            return 1
        return sum((-1)**j * (1 if p is None else P(rows[0], p))
                   * det(rows[1:], cols[:j]+cols[j+1:]) for j, p in enumerate(cols))

    try:
        for n in range(min(M, c)+1):
            for cols in combinations(range(c), n):
                for rows in combinations(range(M), n):
                    if n:
                        yield rows, cols, det(rows, cols)
                    for k in range(M):
                        if k not in rows:
                            yield rows+(k,), cols+(None,), det(rows+(k,), cols+(None,))
    finally:
        det.cache_clear()


def minors_extra(M, c, W, P):
    """Return (one bits, failures) for a table P(row, column)."""
    bits = failures = 0
    for _, _, value in oriented_minors(M, c, P):
        ones = popcount(W, value)
        bits += ones
        failures += ones == 0
    return bits, failures


@lru_cache(None)
def minors_program():
    extra = {"MinorBuild": "entryStep columnStep build pushOne constCol check rawTest augTest augTests",
             "MinorSweep": "colStep rowStep split round minors"}
    assert reader["body"]("MinorBuild", "ptbl")[1] == (
        "⟨r .Ptab,r (.det .idx),r (.det .wid),r (.det .cnt),r (.det .buf),r (.det .tmp),r (.det .tab)⟩")
    return flow.program("minors", extra=extra, primitives={"check"}, arguments=[register])


class GridMinorMachine(DetMachine):
    def run(self, tree):
        return super().run(minors_program() if tree == ("minors",) else tree)


def check_grouping():
    """Compare reflection and aggregated borrow costs to all h=2 masks."""
    M, c, W = 6, 10, 666108795
    d = M+c
    total = 1 + (2*c+2) + (2*M+2) + (2*d+2) + (6*d+1)
    checks = 0
    for word in range(2**d-1, -1, -1):
        cols = tuple(p for p in range(c) if word >> p & 1)
        rows = tuple(q for q in range(M) if word >> (q+c) & 1)
        zeros = (word & -word).bit_length()-1 if word else d
        total += 1 + round_base(M, c, W, cols, rows)
        total += (2*zeros+1) + 1 + (word == 0) + (6*zeros+1)
        if len(cols) == len(rows):
            checks += int(bool(cols)) + M-len(rows)
    total += 1 + (2*d+1) + 2 + (d+1)
    assert checks == 26025
    # On the zero table only constant 1x1 minors pass.
    assert minors_extra(M, c, W, lambda q, p: 0) == (M, checks-M)
    assert total == minors_base(M, c, W)
    assert total + checks*(W+1) <= cost("Minor.minorsCost", M, c, W)
    return 2**d


def isolated_sweep(M, c, W, P, seed=0):
    """Read the two outputs of the isolated machine and check restoration."""
    m = GridMinorMachine([], 5_000_000)
    table = [bool((P(q, p) >> bit) & 1)
             for p in range(c) for q in range(M) for bit in range(W+1)]
    m.stacks.update(Mz=[True]*M, Cn=[True]*c, wid=[True]*(W+1),
                    Ptab=table[::-1], Bad=[True]*seed)
    expected = m.contents()
    m.run(("minors",))
    bad = len(m.stacks["Bad"])
    assert bad >= seed
    if bad:
        expected["Bad"] = [True]*bad
    assert m.contents() == expected
    return m.clock, bad-seed


def simulate():
    """Interpret the actual sweep, including wraps and repeated failures."""
    cases = 0
    for M, c in [(0, 0), (2, 0), (1, 2), (2, 2), (3, 1), (3, 2), (2, 3)]:
        for W in (0, 3):
            for P in (lambda q, p: 0, lambda q, p: (q+1)**(p+1)-3):
                clock, observed = isolated_sweep(M, c, W, P, seed=1)
                bits, failures = minors_extra(M, c, W, P)
                assert observed == failures
                assert clock == minors_base(M, c, W) + bits + failures
                cases += 1
    return cases


if __name__ == "__main__":
    print(f"Compared grouped costs with {check_grouping()} binary masks.")
    print(f"Checked {simulate()} complete minor sweeps against grouped costs and determinant bits.")
