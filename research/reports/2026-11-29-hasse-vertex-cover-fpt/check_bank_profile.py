"""Branch counts and partial clocks of the unmodified point solver.

Do not run the solver. Count the full call tree, including scalar calls,
the M copies of each offset, and visits with a negative unread coordinate.
For one edge with one or two isolated vertices, bound the remaining time
after charging the two determinants at each successor cell separately.
This is conditional arithmetic on the source model, not a machine trace.
"""
from collections import Counter
from itertools import product
from math import comb, prod
from os.path import commonprefix

from check_grid_det import det_ticks
from check_interpolation import dimensions, rejected
from check_lagrange import cost, positive, reader
from check_production import components
from check_segments import census, chains, compare, partition


def check_source():
    for module, name, expected in [
        ("ActiveRoute", "activeTicks", "if x < 0 then 8*w+15 else 14*w+27"),
        ("DimensionRoute", "nextTicks", "4*w+10 + activeTicks w x"),
        ("ShiftSweep", "subtractOffset", "fun i => p i - (a i : ℤ)"),
        ("BankFrame", "shiftedP", "subtractOffset p (roundOffset M r j)"),
        ("PairedRun", "pairedCell", ".seq (.seq (produce pairedFlow) finish) finishCell"),
        ("PairedRun", "pairedFinish",
         "finishLevels prepareLevels pairedCell (closeLevel (.seq Dot.program (copyActive .b)))"),
        ("SystemOperands", "finish", ".seq both (.seq clearTables (.seq levelWord position))"),
        ("SystemDet", "both", ".seq (Det.detFlow (wire false)) (Det.detFlow (wire true))"),
        ("SystemOperands", "finishCost", "Det.detCost n w + Det.detCost n w + "
         "(clearCost n w + (levelWordCost w l + positionCost w))"),
        ("DotLoop", "sumSlots", "times (work 10) (work 9) step"),
        ("DotTerm", "weight", ".seq entry (.seq multiplicity (mulInto alu source save den tmp))"),
        ("DotTerm", "term", ".seq weight (.seq readOrigin (mulInto alu den source save tmp))"),
        ("DotEntry", "entry", ".seq accept (.seq powerWord (.seq (mulByFlow alu z den tmp aux) "
         "(addInto alu source den save tmp)))"),
        ("CloseLevel", "closeLevel", "Flow.seq dot (.seq finishCell releaseLevel)"),
        ("SuccessorDivide", "finishCell", ".seq (divFlow alu) (moveWord c total tmp)"),
        ("ZeroChain", "chainCost", "B + 3*w+10 + r*(22*w+47)"),
    ]:
        assert " ".join(reader["body"](module, name)[1].split()) == expected, name
    for w in range(8):
        for l in range(2**w):
            # startCount, nonfinal pushes, final drain, exit, dropAll total.
            start = 7*w+13 + (2*(w+1)+2) + (3*w+7)
            inc_test = 9*(w+1)+9 + (2*w+4) + 1
            ticks = start + l*(inc_test+1) + (inc_test+w+2) + 1 + w+2
            assert ticks == cost("prepareLevelTicks", w, l) <= cost("prepareLevelCost", w, l)


def ways(caps, r):
    """Completions of the unread r digits of all older offset vectors."""
    return prod(comb(c+r, r) for c in caps)


def profile(M, pop):
    """Histogram by remaining dimension and active value, pooling negatives.

    A state carries a multiset of remaining degree allowances of the
    ancestor cell choices. Its coefficient counts choices already made.
    The unread digits have to be counted even when this node terminates.
    """
    pending = Counter({(): 1})
    hist = Counter()
    for r in reversed(range(len(pop))):
        following = Counter()
        x = pop[r]
        for caps, mult in pending.items():
            negative = mult*ways(caps, r+1)
            for used in product(*(range(min(x, c)+1) for c in caps)):
                v = x-sum(used)
                if v < 0:
                    continue
                rest = tuple(sorted(c-u for c, u in zip(caps, used) if c > u))
                count = mult*ways(rest, r)
                hist[r, v] += count
                negative -= count
                # Zero descent or the scalar child of a positive frame.
                following[rest] += mult
                if v:
                    following[rest+(M,)] += M*mult
            assert negative >= 0
            hist[r, -1] += negative
        pending = following
    hist[-1, 0] = pending.total()
    # One incoming edge except at the root. A positive node has one
    # scalar child and M times the number of admissible offsets.
    assert hist.total() == 1 + sum(
        count*(1 + (M*comb(M+r, r) if x else 0))
        for (r, x), count in hist.items() if r >= 0 and x >= 0)
    return +hist


def literal(M, pop):
    """Small reference without memoization, pruning or path aggregation."""
    hist = Counter()

    def visit(p):
        if not p:
            hist[-1, 0] += 1
            return
        r, x = len(p)-1, p[-1]
        hist[r, max(x, -1)] += 1
        if x < 0:
            return
        visit(p[:-1])
        if x > 0:
            for a in product(range(M+1), repeat=r):
                if sum(a) <= M:
                    for _ in range(M):
                        visit(tuple(p[i]-a[i] for i in range(r)))

    visit(pop)
    return hist


def charges(M, W, hist):
    """Disjoint pieces only. Omit caller tests, bank traversal and closing."""
    ticks = 0
    determinants = Counter()
    for (r, x), count in hist.items():
        if r < 0:
            # Empty-dimension test and oneWord.
            ticks += count*(3*W+5)
            continue
        # nextCoordinate, branch word if negative, and one rewind step.
        ticks += count*((12*W+13 + 3*W+2 if x < 0 else 18*W+19) + 4*W+5)
        if x > 0:
            l = x-1
            prep = cost("prepareLevelTicks", W-1, l)
            assert prep == 25*W+27 + l*(11*W+13)
            ticks += count*(prep+l+1)
            order = M*comb(M+r, r)
            determinants[order] += count*l*order*2
    return ticks, +determinants


def closing(M, W, hist):
    """Every close visits all slots. At active index r each slot uses
    r+1 products to make the power and three more for point, multiplicity
    and bank value. The division kernel runs once after the dot product.
    """
    products = sum(c*M*(r+4) for (r, x), c in hist.items() if x > 0)
    divisions = sum(c for (r, x), c in hist.items() if x > 0)
    return products*cost("mulCost", W) + divisions*cost("Div.ticks", W, W)


def table_cap(w, M, r, h, N):
    """Apply the local row bounds at actual dimensions before majorizing
    by the global parameter factors. Both decoders are still budgeted.
    """
    T = M+3
    assert h <= T and r <= T
    index = cost("indexFactor", h)
    ordinary = cost("ordinaryCap", w, T)
    old_row = cost("access", M, r, w) + cost("Dot.cost", w, h, M, r, T)
    scaled = cost("restCost", w, T) + cost("extraCost", M, r, w+1)
    entry = cost("pairCost", M, r, w+1, index+ordinary, index+old_row+scaled)
    return cost("measureCost", M, r) + cost("populateCost", N, entry)


def residual_cap(n, W):
    """Remove both determinants per cell and the closing arithmetic kernels.

    For the isolated examples only the last three nontrivial dimensions
    can be positive. Use the actual M, a mass bound of M+3 and the local
    exponent-free costs at each level. The initial eight zeros still
    count in the root route. All expression names refer to Lean sources.
    """
    assert n in (3, 4)
    M, h, w = 6, 2, W-1
    B = 0
    for r in range(3):
        l = n-3 if r == 2 else 0
        # Dot.program is needed to close even when there is no successor.
        # After removing the multiplications the remaining dot bound
        # still increases with the active index, which is at most 2.
        c = cost("Dot.cost", w, h, M, 2, M+3) - M*6*cost("mulCost", W)
        assert 0 < c < 100000*W
        if l:
            N = M*comb(M+r, r)
            tables = table_cap(w, M, r, h, N)
            suffix = cost("clearCost", N, w) + cost("levelWordCost", w, l) + cost("positionCost", w)
            c = max(c, tables+suffix)
        # The last finishCellCost is paid exactly once. Leave all of
        # the division costs inside the successor loop in the bound.
        finish = cost("operandCap", M, r, w, l, c) - cost("Div.ticks", W, W)
        B = max(B, cost("frameCharge", M, M+3, w, B, r, finish))
    return (B+3) + 3*w+10 + 11*(22*w+47) + 2 + (8*W+8) + (8*W+6)


def interval(n):
    """Bounds on one paired run, including its unique interpolation and halt."""
    edges = {(0, 1)}
    core, groups = partition(n, edges)
    assert core == [0, 1] and list(groups) == [(0, 1)]
    pop = census(n, edges, (0, 1))
    assert pop == (1, 1, n-2)+(0,)*8
    hist = profile(6, pop)
    assert hist == literal(6, pop)
    G, _, W = dimensions(2, n)
    assert rejected(2) == {1}
    a = G-1
    partial, dets = charges(6, W, hist)
    assert dets == ({} if n == 3 else {168: 336})
    det = sum(c*det_ticks(d, W-1) for d, c in dets.items())
    close = closing(6, W, hist)
    assert close == 2646*cost("mulCost", W) + 99*cost("Div.ticks", W, W)
    cap = residual_cap(n, W)
    assert 0 < partial <= cap
    answer, last, cuts = compare(n, edges)
    assert len(cuts) == 1 and answer == groups[0, 1]
    outside = last+cuts[0][0]
    _, clean, prep, sweep, setup, grid_bound = components(2, n)
    known = outside + clean + prep + sweep + setup + positive(a, W, n*n+2)
    lo = known + a*(det+close+partial)
    hi = known + grid_bound + a*(det+close+cap)
    prefix = commonprefix([str(lo), str(hi)])
    assert len(str(lo)) == len(str(hi))
    print(f"n={n}, outside {outside}, per sample {hist}, determinants {dets}.")
    root_low, root_high = str(det+close+partial), str(det+close+cap)
    print(f"Root shares {len(commonprefix([root_low, root_high]))} of {len(root_high)} digits, "
          f"remainder at most {len(str(cap))} digits.")
    print(f"Paired inclusive interval [{lo}, {hi}]")
    print(f"Common {len(prefix)} of {len(str(hi))} digits: {prefix}. Adaptive adds 11.")
    return lo, hi


def check():
    check_source()
    tests = 0
    for M, r in [(1, 4), (2, 3), (3, 3)]:
        for pop in product(range(3), repeat=r):
            assert profile(M, pop) == literal(M, pop)
            tests += 1
    print(f"Matched {tests} literal trees on small alphabets.")
    for n in (3, 4):
        interval(n)
    # A high nonzero outsider type exercises the deferred lower digits.
    edges = chains(3, 0)
    core, groups = partition(3, edges)
    assert len(groups) == 1
    pop = census(3, edges, next(iter(groups)))
    hist = profile(6, pop)
    assert max(pop) == 1 and not charges(6, 12, hist)[1]
    print(f"Chain census {pop}, visits {hist.total()}, no successor determinants.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
