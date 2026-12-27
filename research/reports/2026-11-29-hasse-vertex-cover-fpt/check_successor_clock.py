"""Predict durations for repeated positive coordinates on the original machine.

Compute assembly charges from addressing and branch lengths, separately
from determining the signs of the two determinants. These are independent
Python calculations. They do not constitute execution at full width.
"""
import argparse
import json
from functools import lru_cache
from itertools import product
from os.path import commonprefix
from pathlib import Path

from check_grid import grid_interval
from check_grid_det import det_ticks
from check_grid_growth import growth
from check_interpolation import dimensions, entries, reference, rejected
from check_lagrange import cost as source_cost, positive
from check_outside_clock import timing
from check_production import components
from check_segments import census, compare, unary_list
from check_unit_clock import ISOLATED, cost, dot, entry, multiplicity, offsets, root, transfer, unit_root
from check_width import source_scale


def length(a):
    return sum(a)+len(a)


def bumped(a, j):
    return a[:j]+(a[j]+1,)+a[j+1:]


@lru_cache(None)
def basis(M, r):
    return offsets(M, r)[2][::-1]


def addresses(M, r):
    cols = tuple(product(basis(M, r), range(M)))
    rows = tuple(product(basis(M-1, r), range(M+r)))
    assert len(cols) == len(rows)
    return cols, rows


def ordinary_matrix(h, m, r, t):
    """CE and PC rows in the machine's two compressed orders."""
    D, B = entries(h)
    M = len(m)
    cols, rows = addresses(M, r)
    index = {x: i for i, x in enumerate(cols)}
    A = []
    for a, tag in rows:
        row = [0]*len(cols)
        if tag < M:
            row[index[a, tag]] = 1
            for j in range(r):
                row[index[bumped(a, j), tag]] = -(D[tag][j]+t*B[tag][j])
        else:
            j = tag-M
            for k, x in enumerate(m):
                row[index[bumped(a, j), k]] = x*(D[k][j]+t*B[k][j])
        A.append(row)
    return A


@lru_cache(None)
def determinant_differences(h, m, r, first):
    """Head of each forward-difference row, through matrix order N."""
    N = len(m)*len(basis(len(m), r))
    d = [reference["det"](ordinary_matrix(h, m, r, t)) for t in range(first, first+N+1)]
    row = []
    while d:
        assert d[0].denominator == 1
        row.append(d[0].numerator)
        d = [y-x for x, y in zip(d, d[1:])]
    return tuple(row)


def negative_base(h, m, r, first):
    """Check the finite sign conditions of SystemTables.baseDet_sign."""
    row = determinant_differences(h, m, r, first)
    assert row[0]
    sign = -1 if row[0] < 0 else 1
    assert all(sign*x >= 0 for x in row)
    return sign < 0


@lru_cache(None)
def ranks(M, r):
    """Price a rank from its first decrement to the wrap and drop.
    Insert the accepted tuple before charging its own test.
    """
    control = 1+r*M+r+1
    result = {}
    for ds in product(range(M+1), repeat=r):
        a = ds[::-1]
        s = sum(a)
        zeros = next((i for i, x in enumerate(a) if x), r)
        control += zeros*(2*M+6)+3+(zeros == r)
        if s <= M:
            result[a] = control
        control += 1 + (2*length(a)+2 + 3*min(s, M)+3 + s+1) + 1 + (s <= M)
    assert tuple(result) == basis(M, r)
    assert control-len(result)+2*r+2+r*(2*M+4)+1 == offsets(M, r)[1]
    return result


def park(a):
    return 2*length(a)+2 + 2*transfer(a)


def keep(M, a):
    return 3*length(a)+3 + ranks(M, len(a))[a] + 2*transfer(a)


@lru_cache(None)
def decode(M, r, address, row):
    """Include the shorter final comparison on division by the stride.
    Rows have a smaller offset cap and a longer final block.
    """
    bound, d = (M-1, M+r) if row else (M, M)
    i, k = divmod(address, d)
    setup = 2*address+2+2*M+2 + (2*r+2+1+1 if row else 0)
    split = i*((3*d+3)+(3*d+2)+1+1)+(3*k+3)+1+d+1
    find = offsets(bound, r)[1]
    for j, a in enumerate(basis(bound, r)):
        find += keep(bound, a)+3*min(i, j)+3+j+1+1
        if i == j:
            find += 3*length(a)+3
    return setup + split + find + i+1


@lru_cache(None)
def match(a, b, j=None):
    """Copy first. The equality loop consumes the mismatching bits."""
    ticks = 3*(length(a)+length(b))+6
    if j is not None:
        ticks += 2*j+2 + 2*transfer(a[:j])+1+j+1
        a = bumped(a, j)
    e = len(commonprefix([unary_list(a), unary_list(b)]))
    return ticks + e+1 + max(0, length(a)-e-1)+1 + max(0, length(b)-e-1)+1


def branch(M, tag):
    return 3*min(tag, M)+3+1+(3*M+2 if tag >= M else 0)


def ordinary(h, W, m, a, tag, b, k):
    M, r = len(m), len(a)
    ticks = branch(M, tag)+2*(M+k+2)+length(a)+1+length(b)+1+2*W+2
    zero = 3*W+2
    if tag >= M:
        j = tag-M
        ticks += 2*(r+j+2)+match(a, b, j)+1
        if bumped(a, j) != b:
            return ticks+zero
        return ticks+entry(h, W, k, j)+multiplicity(W, m, k)+cost("productCost", W)+2*W+2
    ticks += 3*min(k, tag)+3+1+tag+1
    if k != tag:
        return ticks+zero
    ticks += match(a, b)+1
    if a == b:
        return ticks+zero+2
    ticks += zero+2*r+2
    for j in range(r):
        ticks += match(a, b, j)+1
        if bumped(a, j) == b:
            ticks += W+1+entry(h, W, k, j)+6*W+6
    return ticks


def right(h, W, m, level, a, tag):
    """Decode is charged separately. Use the *column* rank for both reads."""
    M, r = len(m), len(a)
    i = basis(M, r).index(a)
    rank = ranks(M, r)[a]
    ticks = (3*length(a)+3+rank+cost("exposeCost", i, M, W)+dot(h, W, m, r)
             + 2*i*M*W+2+i+1 + 4*W+4+branch(M, tag))
    if tag < M:
        return (ticks + 2*tag+2+2*length(a)+2+rank+cost("mulUCost", i, M)
                + cost("Records.readCost", i*M+tag, W)+i+1
                + 2*(M+tag+2)+entry(h, W, tag, r)+cost("levelWordCost", W-1, level)
                + 2*cost("productCost", W)+8*W+8)
    j = tag-M
    return (ticks + multiplicity(W, a, j)+2*r+2+1+3*j+2
            + cost("Records.readCost", r-1-j, W)+8*W+8+length(a)+1+j+1
            + cost("productCost", W))


def mark(M, target, b, k, col):
    i = target//M
    return (keep(M, b)+2*k+2+cost("mulUCost", i, M)
            + 3*min(col, target)+3+target+1+i+1)


def table_times(h, W, m, r, level):
    """Yield one duration per replacement. Sum the N² target-independent
    ordinary records just once. Every target pays for every ordinary record
    and N right sides, even when the replacement column is zero.
    """
    M = len(m)
    cols, rows = addresses(M, r)
    N = len(cols)
    measure = offsets(M, r)[1] + len(basis(M, r))*(2*M+2)
    populate = 2*N+2 + cost("buildCost", N, N, 0) + N+1
    both = sum(ordinary(h, W, m, a, tag, b, k) for b, k in cols for a, tag in rows)
    both += N*sum(decode(M, r, p, False)+2*length(b)+2+k+1
                  for p, (b, k) in enumerate(cols))
    row = sum(decode(M, r, q, True) for q in range(N))
    both += N*row
    dispatch = N*N*(1+2*W+2) + N*(N-1)*(3*W+3) + N*(2*W+2)
    rhs = row + sum(right(h, W, m, level, a, tag) for a, tag in rows)
    for x, (b, k) in enumerate(cols):
        marks = N*sum(mark(M, x, b, k, p) for p in range(N))
        yield (measure+populate+both+marks+dispatch+rhs+(1+N*N+N)*park(b))


def division(W, sx=False, sy=False):
    return (11+2*sx+2*sy)*(W+1)+cost("Div.ticks", W, W)+2*W+2


@lru_cache(None)
def successor(h, W, m, p, level, negative):
    """One complete level including its entry test. At positive t all
    sample coefficients are positive. The new word vanishes precisely
    when some inactive offset exceeds the corresponding target.
    """
    M, r, w = len(m), len(p), W-1
    blocks = basis(M, r)
    N = M*len(blocks)
    control = offsets(M, r)[1]+len(blocks)*(2*M+2+1)+N*(4*W+3+1)
    finish = (2*det_ticks(N, w)+cost("clearCost", N, w)
              + cost("levelWordCost", w, level)+cost("positionCost", w))
    tables = sum(table_times(h, W, m, r, level))
    quotients = M*sum(division(W, negative and all(x <= y for x, y in zip(a, p)), negative)
                      for a in blocks)
    return 1+control+tables+N*finish+quotients+(3*N*W+2)+1


@lru_cache(None)
def signs():
    """First two inactive columns, one edge and at least two isolates."""
    m = (1,)*6
    short = [reference["det"](ordinary_matrix(2, m, 2, t)) for t in (2, 3, 4)]
    assert all(short) and [d < 0 for d in short] == [False, True, False]
    assert negative_base(2, m, 2, 5)
    assert rejected(2) == {1}
    return sum(d > 0 for d in short)


@lru_cache(None)
def grid(n):
    if n == 3:
        return grid_interval(2, 3)[:2]
    delta = growth(2, n-1).grid
    lo, hi = grid(n-1)
    return lo+delta, hi+delta


def interval(n):
    assert n >= 3
    edges = {(0, 1)}
    pop = census(n, edges, (0, 1))
    assert pop == (1, 1, n-2)+(0,)*8
    G, _, W = dimensions(2, n)
    small = signs()

    def duration(negative):
        levels = []

        def step(h, W, m, p, level):
            assert m == (1,)*6 and p == (1, 1)
            levels.append(level)
            return successor(h, W, m, p, level, negative)

        result = root(2, W, pop, step)
        assert levels == list(range(n-3))
        return result

    plus, minus = duration(False), duration(True)
    unit, work, surcharge = edge_parts(W, n-3)
    assert plus == unit + work and minus == unit + work + surcharge
    _, last, cuts = compare(n, edges)
    outside = timing(n, edges)
    assert len(cuts) == 1 and outside.last == last
    assert outside.cuts == [(t, j) for t, j, _ in cuts]
    assert timing(n, edges, adaptive=True).total == outside.total+11
    _, clean, prep, sweep, setup, _ = components(2, n)
    known = (outside.total + clean+prep+sweep+setup
             + small*plus + (G-1-small)*minus + positive(G-1, W, n*n+2))
    lo, hi = grid(n)
    print(f"n={n} G={G} W={W} positive base at {small} points, negative at {G-1-small}.")
    print(f"Positive-base root {plus}. Negative-base surcharge {minus-plus}.")
    print(f"Paired duration excluding the grid {known}.")
    for delta in (0, 11):
        bounds = [str(known+x+delta) for x in (lo, hi)]
        print(f"Offset {delta}, {len(commonprefix(bounds))} common leading digits of {len(bounds[1])}.")
    return known+lo, known+hi, outside.total, plus


def edge_parts(W, levels):
    """Decompose the root at fixed width using the 49 raw offset trials."""
    rates = []
    for j in range(49):
        b, a = divmod(48-j, 7)
        if a+b <= 6:
            rates.append(4 if a <= 1 and b <= 1 else 2)
    assert (len(rates)*6, rates.count(4)*6, sum(rates)*6) == (168, 24, 384)
    unit = unit_root(2, W, ISOLATED)
    assert unit == 5688*W**2 + 206049*W + 839536
    work = levels*(11*(W-1)+25) + sum(
        successor(2, W, (1,)*6, (1, 1), i, False) for i in range(levels))
    if levels:
        first = successor(2, W, (1,)*6, (1, 1), 0, False) + 11*(W-1)+25
        correction = (levels*(levels-1)//2)*(192024*W+234696)
        assert divmod(work-correction, levels) == (first, 0)
    return unit, work, levels*sum(rates)*6*(W+1)


def decimal_terms(value):
    """Split a long numeral into reviewable decimal blocks, highest first."""
    terms = []
    power = 0
    while value:
        value, chunk = divmod(value, 10**72)
        terms.append(f"{chunk}*10^{power}" if power else str(chunk))
        power += 72
    return " +\n  ".join(reversed(terms)) or "0"


def edge_statement(n, controller, grid_ticks, base, paired):
    """Render the four arithmetic inputs separately from the two cutoffs."""
    k = n+60_555_264
    G, _, W = dimensions(2, n)
    S, clean, prep, sweep, setup, _ = components(2, n)
    assert k == G-1 and S == k*(k+3)//2
    extra = (n-3)*384*(W+1)
    common = clean + prep + sweep + setup + positive(k, W, n*n+2)
    assert paired == controller + k*base + (k-2)*extra + grid_ticks + common
    projection = {3: "1", 4: "2.1", 5: "2.2.1", 6: "2.2.2"}[n]
    numbers = f"""def edgeBase{n} :=
  {decimal_terms(base)}

def edgePaired{n} :=
  {decimal_terms(paired)}"""
    if n == 3:
        assert base == 5688*W**2 + 206049*W + 839536 and extra == 0
        return numbers + f"""

theorem edge_prediction_3 (signs : EdgePass)
    (grid : gridFixed 2 3 + Layout.gridVisits 2 3 (Minor.compactInspection (Layout.width 2 3)) =
      {grid_ticks}) :
    EdgeBudgets 0 edgePaired3 := by
  have price : edgeUnitPrice (Reader.pairWidth 2 3) = edgeBase3 := by decide
  have prices : EdgePrices 0 {grid_ticks} edgeBase3 := by
    refine ⟨signs, grid, ?_⟩
    intro t _ _
    rw [edge_root_three, price]
    simp [rootPattern, edgeExtra]
  exact of_prices (o := {controller}) edge_outside_prices.{projection} prices (by decide)"""
    return numbers + f"""

theorem edge_prediction_{n} (signs : EdgePass) (system : EdgeSystemSigns)
    (grid : gridFixed 2 {n} + Layout.gridVisits 2 {n} (Minor.compactInspection (Layout.width 2 {n})) =
      {grid_ticks})
    (first : edgeAdvance (Reader.pairWidth 2 {n} - 1) =
      firstPrice (Reader.pairWidth 2 {n}) {n-3} edgeBase{n}) :
    EdgeBudgets {n-3} edgePaired{n} := by
  have base : edgeUnsigned {n-3} = edgeBase{n} := by
    rw [edgeUnsigned, edge_unit_price_{n}, edge_work_total, first]
    decide
  exact of_prices (o := {controller}) edge_outside_prices.{projection}
    (edge_prices (m := {n-3}) signs system grid base) (by decide)"""


def absolute_predictions(correction, *, statements=None):
    """Shift the interval floor once, then add the exact grid increments.

    For this family h=2 and only the ordering (0,1) survives. Each
    adaptive run adds 3*h+5 transitions. Supply the correction computed
    separately by check_grid_absolute.py --full.
    """
    previous = None
    for n in range(3, 7):
        lo, hi, controller, base = interval(n)
        g, upper = grid(n)
        assert hi-lo == upper-g and 0 <= correction <= hi-lo
        paired = lo+correction
        if previous:
            change = lo-previous[0]
            assert change == hi-previous[1] and change > 0
            print(f"Predicted change from {n-1} to {n} for either program {change}.")
        previous = lo, hi
        if statements is not None:
            statements.append(edge_statement(n, controller, g+correction, base, paired))
        yield dict(n=n, grid=str(g+correction), paired=str(paired), adaptive=str(paired+11))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--absolute", action="store_true",
                        help="apply the full grid correction and compare every published digit")
    args = parser.parse_args()
    if args.absolute:
        shared = Path(__file__).with_name("HasseEdgeShared.lean").read_text()
        assert f"def edgeScaleTicks :=\n  {source_scale(2, source_cost)}\n" in shared
        expected = json.loads(Path(__file__).with_name("clock-predictions.json").read_text())
        statements = []
        results = list(absolute_predictions(expected["grid_2_3"]["correction"], statements=statements))
        assert results[0]["grid"] == expected["grid_2_3"]["grid"]
        assert results == expected["one_edge"]
        source = Path(__file__).with_name("HasseEdgePredictions.lean").read_text()
        assert "\n\n".join(statements) in source
        print("Matched the four conditional Lean statements and their component prices.")
        print("Matched all four grid predictions and all eight predicted halt times.")
    else:
        # Retain the independent interval and consecutive-difference checks.
        list(absolute_predictions(0))
