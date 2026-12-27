"""Exact algebraic replay of the large interpolation calls in PR 187.

The controller outside these calls runs in check_flow.Machine. Within a
call, interpret the unary builders by length and represent the whole mask
by its missing indices. Represent the records by a coefficient polynomial.
This does not simulate the recursive bank or count its transitions.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path

import check_flow as flow

reference = run_path(str(Path(__file__).with_name("le-vertex-cover-fpt.py")))


def entries(h):
    """D and B, including the active column omitted from the mask."""
    slots = range(2*h + 2)
    intervals = [(lo, h-back) for lo in range(h+1) for back in range(h+1)]
    D = [[int(i == 2*j+2) for j in range(h)] +
         [int(i % 2 and lo <= i//2 <= hi) for lo, hi in intervals] for i in slots]
    B = [[(i+1)**(j+1) for j in range(len(D[0]))] for i in slots]
    return D, B


def at(p, t):
    value = 0
    for c in reversed(p):
        value = value*t+c
    return value


def extend(p, a, b, out):
    """Add p(t) (a + bt) to a coefficient array."""
    for j, c in enumerate(p):
        out[j] += a*c
        out[j+1] += b*c


def minor_polynomials(h):
    """Yield the nonconstant tests once in sorted row and column order.
    Index -1 denotes the constant column. The stack machine additionally
    tests each choice of appended row and puts the constant column last.
    """
    D, B = entries(h)
    m, c = len(D), len(D[0])-1

    @lru_cache(None)
    def minor(rows, cols):
        if not rows:
            return (1,)
        i, *tail = rows
        result = [0]*(len(cols)+1)
        for j, col in enumerate(cols):
            a, b = (1, 0) if col == -1 else (D[i][col], B[i][col])
            sign = (-1)**j
            extend(minor(tuple(tail), cols[:j]+cols[j+1:]), sign*a, sign*b, result)
        if cols[0] == -1:
            assert result.pop() == 0
        assert result[-1] != 0
        return tuple(result)

    seen = 0
    for k in range(1, m+1):
        for cols in combinations(range(-1, c), k):
            if cols == (-1,):
                continue
            for rows in combinations(range(m), k):
                p = minor(rows, cols)
                seen += 1
                yield cols[0] == -1, p
    assert seen == sum(comb(c, k)*(comb(m, k)+comb(m, k+1)) for k in range(1, m+1))
    minor.cache_clear()


@lru_cache(None)
def rejected(h):
    """Find all positive integer roots of every tested minor, exactly.

    All shorter inactive alphabets use subsets of these columns. Include
    the column of ones as -1. A cofactor expansion keeps ascending powers
    of t. For t > sum(abs(lower coefficients))/abs(leading coefficient),
    the leading term strictly dominates all others together.
    """
    assert h in (0, 2)
    failures = Counter()
    seen = 0
    for _, p in minor_polynomials(h):
        seen += 1
        last = sum(map(abs, p[:-1])) // abs(p[-1])
        for t in range(1, last+1):
            if not at(p, t):
                failures[t] += 1
    print(f"h={h}, {seen} minor polynomials, failures by positive point {dict(failures)}")
    return frozenset(failures)


@lru_cache(None)
def records(h, population):
    """Produce the sample record function by convolution over Z[t].

    The coefficient array at each node has degree at most the remaining
    population mass. The last slot contributes one only at zero mass.
    """
    D, B = entries(h)
    assert len(population) == len(D[0])

    @lru_cache(None)
    def coeff(i, pop):
        if i == len(D):
            return (int(not any(pop)),)
        out = list(coeff(i+1, pop))
        out.extend([0]*(sum(pop)+1-len(out)))
        for j, p in enumerate(pop):
            if p:
                child = coeff(i, pop[:j]+(p-1,)+pop[j+1:])
                extend(child, D[i][j], B[i][j], out)
        return tuple(out)

    p = coeff(0, population)
    coeff.cache_clear()
    assert len(p) == sum(population)+1
    return p


def signed_sum(samples, G):
    """The signed binomial sum on 1..G in the Newton basis at 1.

    Summing (-1)^(t-1) binom(G,t) (1+x)^(t-1) gives
    (1-(-x)^G)/(1+x). The coefficient of x^j is (-1)^j below G.
    Thus n+1 forward differences include all G terms of a degree-n sum.
    """
    result, sign = 0, 1
    while samples and G:
        result += sign*samples[0]
        samples = [b-a for a, b in zip(samples, samples[1:])]
        sign = -sign
        G -= 1
    return result


def recover(p, G, missing):
    """Remove each missing node e by multiplying the full-grid weight
    by (e-t)/e. This also zeros its own term. Use every grid point in
    the binomial identity, without generating the large binomials.
    """
    assert all(1 <= e <= G for e in missing)
    assert len(p) + len(missing) <= G
    samples = [at(p, t)*prod(e-t for e in missing)
               for t in range(1, len(p)+len(missing)+1)]
    answer, rem = divmod(signed_sum(samples, G), prod(missing))
    assert rem == 0
    return answer


BUILDERS = {"GridSize": "widthF", "UnaryPower": "powerU", "WidthBuilder": "finishWidth",
            "Scale": "dimensions sampleFactorFlow degreeFlow entryFlow scaleFlow buildScale prepare"}
UNARY = {"put", "dropAll", "copyAll", "mulU", "pow2U", "powerU"}


@lru_cache(None)
def builders():
    """Read both pieces of unary code, preserving their stack arguments."""
    return (flow.program("sizes", extra=BUILDERS, primitives=UNARY, arguments=[flow.layout]),
            flow.program("prepare", extra=BUILDERS, primitives=UNARY))


def lengths(tree, initial):
    s = Counter(initial)

    def run(tree):
        op, *args = tree
        if op == ".seq":
            run(args[0])
            run(args[1])
            return
        assert op in UNARY and len(set(args)) == len(args)
        if op == "put":
            assert args[1] is True
            s[args[0]] += 1
        elif op == "dropAll":
            s[args[0]] = 0
        elif op == "copyAll":
            x, y, tmp = args
            assert not s[tmp]
            s[y] += s[x]
        elif op == "mulU":
            x, save, y, out, tmp = args
            assert not s[save] and not s[tmp]
            s[out] += s[x]*s[y]
        else:
            exp, save, out, *tail = args
            base = 2 if op == "pow2U" else s[tail.pop(0)]
            assert base > 0 and not any(s[key] for key in [save, out, *tail])
            s[out] = base**s[exp]

    run(tree)
    return +s


@lru_cache(None)
def dimensions(h, n):
    sizes, prepare = builders()
    before = {"slot.core": h, ".size": n}
    result = lengths(sizes, before)
    G, W = result["slot.grid"], result["grid.Wd"]
    r, m = h+(h+1)**2, 2*h+2
    assert G == n+1+r*2**(r+m)*(m+1)*m
    assert W == r*(m*r+G+r)+1
    assert result == Counter(before, **{"slot.grid": G, "grid.Wd": W})
    bank = {"core": h, "size": n, "grid": G, "mask": G, "counts": n+r}
    result = lengths(prepare, bank)
    R, M = 2*h+(2*h+1)**2, 4*h+2
    entries = 1+(1+R*2**(R+M)*(M+1)*M)*(M+1)**R
    scale = 1+2**(16*(2*h+1)**2)+(1+R*entries)*(M+2*R+1)+1
    width = 8*(scale*(n+1))**3
    assert result == Counter(bank, pw=width)
    return G, W, width


def check_wiring():
    """Refuse to apply the summaries if the calls or shared ports change."""
    defs = flow.definitions()
    assert defs["pairedInterpolation"][1] == ".seq (Layout.gridOf layout) (pairedReconstruction prepare)"
    assert defs["gridOf"][1] == ".seq (sizes r) (gridMask r)"
    fields = {
        "PairedRun": [".seq (mounted builder pairedSample) (Lagrange.lagrangeFlow lag (.work .wd) (.work .out))"],
        "SweepMount": [
            "invoke (.seq clean (.seq q (fromMask p))) (Sum.inl (Sum.inl (Sum.inl ()))) wire",
            "| .cnt => slot idx | .tab => slot tab | .den => slot den | .pw => slot pw",
            "if u = .grid .G then slot grid else if u = .grid .Mask then slot mask else "
            "if u = .Wd then slot z else if u = .Qc then slot a else "
            "if u = .Pc then slot b else if u = .Dt then slot d else if u = .Bt then slot e",
            ".seq (dropAll z) <| .seq (dropAll a) <| .seq (dropAll b) <| .seq (dropAll d) (dropAll e)"],
        "SampleRound": [".seq (Reader.reader mask grid save source idx aux) (evaluate p)",
                        ".seq (transferAll source samples tmp) (.seq (sweep p) (oneWord pw tmp den))"],
        "SampleSweep": [".seq p <| .seq (moveWord total tab tmp) (moveWord z tab tmp)"],
    }
    for module, parts in fields.items():
        src = " ".join(flow.source(module).split())
        assert all(src.count(part) == 1 for part in parts), module


def lagrange_pair(points, width):
    """Compute the actual unreduced pair at small sizes. Guard the
    signed width by bit length, never by constructing a width-bit word.
    """
    num, den = 0, 1
    for t, v in points:
        a = v*prod(u for u, _ in points if u != t)
        b = prod(u-t for u, _ in points if u != t)
        left, right = num*b, a*den
        num, den = left+right, den*b
        assert max(map(abs, [a, b, left, right, num, den])).bit_length() < width
    assert den and num % den == 0
    return num, den


@lru_cache(None)
def interpolate(h, pop):
    n = sum(pop)
    G, grid_width, width = dimensions(h, n)
    missing = rejected(h)
    assert missing == ({1} if h else set())
    p = records(h, pop)
    D, B = entries(h)
    assert min(p) >= 0 and at(p, G).bit_length() < width
    # A Leibniz bound also covers every augmented minor, including
    # coefficients formed from the largest inactive column.
    cap = 1+G*len(D)**(len(pop)-1)
    assert (factorial(len(D))*cap**len(D)).bit_length() < grid_width

    def audit(t):
        A = [[a+t*b for a, b in zip(row, powers)] for row, powers in zip(D, B)]
        v = at(p, t)
        assert v == reference["reference"](A, pop, (1,)*len(D))
        return t, v

    if h:
        points = [audit(t) for t in range(2, n+3)]
        audit(1)
        audit(G//2)
        audit(G)
    else:
        points = [audit(t) for t in range(1, G+1)]
    ans = recover(p, G, missing)
    num, den = lagrange_pair(points, width)
    assert ans == num//den == p[0]
    return ans


def unary_counts(bits):
    pop, count = [], 0
    for bit in bits:
        if bit:
            count += 1
        else:
            pop.append(count)
            count = 0
    assert count == 0
    return tuple(pop)


class AlgebraicMachine(flow.Machine):
    """Use exact arithmetic for the subflow, then resume the parsed
    controller. The clock and fuel here cover *only* the outer code.
    """

    def run(self, tree):
        if tree[:2] != ("observe", "pairedInterpolation"):
            return super().run(tree)
        s = self.contents()
        n, h, w = (len(s.get(key, [])) for key in (".size", "slot.core", ".work.wd"))
        assert w == n*n+2
        assert len(s.get(".source", [])) == n*n
        assert all(all(s.get(k, [])) for k in (".size", "slot.core", ".work.wd"))
        assert all(not k.startswith(("grid.", "slot.", "lag.")) or k in ("slot.core", "slot.counts")
                   for k in s)
        assert ".work.out" not in s
        pop = unary_counts(s["slot.counts"])
        assert sum(pop) == n and len(pop) == h+(h+1)**2
        result = interpolate(h, pop)
        assert result.bit_length() < w
        self.observed["pairedInterpolation"].append((h, pop, result))
        self.stacks[".work.out"] = [bool((result >> j) & 1) for j in reversed(range(w))]


def complete(body, bits, count):
    m = AlgebraicMachine(bits, 1_000_000)
    assert m.framed(body) and m.contents() == {".output": flow.digits(count)}
    calls = m.observed["pairedInterpolation"]
    assert len(calls) == 1 and not m.observed["unitCoefficient"]
    return m.clock, calls[0]


def proper_replay(body, original, pred, expected, population):
    n = len(pred)
    bits = flow.encode(n, {(i, j) for i in range(n) for j in range(n) if pred[j] >> i & 1})
    outer, call = complete(body, bits, expected)
    old_outer, old_call = complete(original, bits, expected)
    assert call == old_call and outer == old_outer + 11
    assert call[:2] == (2, population)


def predictions():
    """Rows for the Lean convolution check. Each includes the raw grid
    size and a sample at its far endpoint, outside the short grid.
    """
    if not __debug__:
        raise RuntimeError("enable assertions for interpolation replay")
    check_wiring()
    original = flow.program("pairedBody")
    rows = []
    cases = [(f"antichain {n}", n, set(), factorial(n)) for n in range(6)]
    cases += [("edge", 2, {(0, 1)}, 1), ("isolated", 3, {(0, 1)}, 3),
              ("chain", 3, {(0, 1), (0, 2), (1, 2)}, 1),
              ("twins", 4, {(0, 1)}, 12)]
    for name, n, rel, expected in cases:
        _, (h, pop, value) = complete(original, flow.encode(n, rel), expected)
        assert h == (2 if rel else 0)
        G, _, width = dimensions(h, n)
        endpoint = at(records(h, pop), G)
        rows.append((name, G, width.bit_length(), endpoint, value, expected))
    return rows


def recursive_probes():
    """Compare with the independent recursive rational solver at every
    short-grid node and at the last original node. The repeated type
    forces a successor solve with 6 * binom(8, 2) = 168 unknowns.
    """
    D, B = entries(2)
    for copies in (1, 2):
        pop = (1, 1, copies)+(0,)*8
        n = sum(pop)
        G, _, width = dimensions(2, n)
        p = records(2, pop)
        points = []
        for t in [*range(2, n+3), G]:
            assert t not in rejected(2)
            A = [[a+t*b for a, b in zip(row, powers)] for row, powers in zip(D, B)]
            v = reference["comom"](A, pop)
            assert v == at(p, t)
            if t < G:
                points.append((t, int(v)))
        num, den = lagrange_pair(points, 40 if copies == 1 else width)
        assert num == den*recover(p, G, rejected(2))
        if copies == 1:
            assert (num, den) == (432, 144)
        print(f"{copies} isolated, {len(points)+1} recursive samples including {G}, "
              f"short pair ({num}, {den})")


def check():
    for row in predictions():
        print(*row)
    # Compare the compressed sum with literal Lagrange sums on every
    # nonempty subgrid, including nonconsecutive holes at either end.
    tests = 0
    for g in range(1, 9):
        for mask in range(1, 1 << g):
            missing = {t for t in range(1, g+1) if not (mask >> (t-1)) & 1}
            p = tuple((-1)**i*(i+3) for i in range(g-len(missing)))
            points = [(t, at(p, t)) for t in range(1, g+1) if t not in missing]
            assert recover(p, g, missing) == reference["interp0"](points) == p[0]
            tests += 1
    recursive_probes()
    print(f"Checked {tests} subgrids and the 40-bit proper-core pair. No TM2 clock or Lean execution.")


if __name__ == "__main__":
    check()
