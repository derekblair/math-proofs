"""Construct polynomial row combinations for the one-edge sign certificate.

All polynomials use ascending powers of t - 5. Keep a primitive integer
row after each elimination. Only the resulting combinations of original
rows are needed by the Lean checker.
"""
import argparse
from collections import Counter
from itertools import zip_longest
from math import gcd, prod
from pathlib import Path
from textwrap import fill

from check_sign_clock import minor_factors
from check_successor_clock import ordinary_matrix


def trim(p):
    while p and not p[-1]:
        p.pop()
    return tuple(p)


def sub(p, q):
    return trim([a-b for a, b in zip_longest(p, q, fillvalue=0)])


def mul(p, q):
    if not p or not q:
        return ()
    out = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return tuple(out)


def at(p, x):
    a = 0
    for y in reversed(p):
        a = x*a+y
    return a


def primitive(p):
    if not p:
        return p
    d = gcd(*p)*(1 if p[-1] > 0 else -1)
    return tuple(x//d for x in p)


def common(p, q):
    p, q = primitive(p), primitive(q)
    while q:
        if len(q) == 1:
            return (1,)
        while len(p) >= len(q):
            p = primitive(sub(mul(p, (q[-1],)), (0,)*(len(p)-len(q))+mul(q, (p[-1],))))
        p, q = q, p
    return p


def divide(p, q):
    out = [0]*(len(p)-len(q)+1)
    while p:
        i = len(p)-len(q)
        assert i >= 0 and p[-1] % q[-1] == 0
        out[i] = p[-1]//q[-1]
        p = sub(p, (0,)*i+mul(q, (out[i],)))
    return tuple(out)


def eliminate(a, b, col):
    r = {j: z for j in a.keys() | b.keys()
         if (z := sub(mul(b[col], a.get(j, ())), mul(a[col], b.get(j, ()))))}
    d = gcd(*(x for f in r.values() for x in f))
    g = ()
    for f in sorted(r.values(), key=len):
        g = common(g, f)
        if len(g) == 1:
            break
    divisor = mul((d,), g)
    return {j: divide(f, divisor) for j, f in r.items()}


def stable(p):
    return (p and all(x*p[0] >= 0 for x in p) and
            all(at(p, t) for t in (-3, -2, -1, 0)))


def matrix():
    a, b = (ordinary_matrix(2, (1,)*6, 2, t) for t in (5, 6))
    return [{j: trim([c, d-c]) for j, (c, d) in enumerate(zip(x, y, strict=True)) if c or d}
            for x, y in zip(a, b, strict=True)]


def echelon(A):
    """Negative keys track combinations of original rows.

    Among pivots with constant sign from 5 onwards, minimize a bound
    on fill-in, then the number of coefficients to be propagated.
    """
    work = {i: {**x, ~i: (1,)} for i, x in enumerate(A)}
    while work:
        counts = Counter(j for x in work.values() for j in x if j >= 0)

        def score(i, j):
            x = work[i]
            return ((counts[j]-1)*(sum(k >= 0 for k in x)-1),
                    (counts[j]-1)*len(x), len(x[j]), i, j)

        _, _, _, i, j = min(score(i, j) for i, x in work.items()
                             for j, y in x.items() if j >= 0 and stable(y))
        x = work.pop(i)
        yield i, j, {~k: v for k, v in x.items() if k < 0}, {k: v for k, v in x.items() if k >= 0}
        for k, y in work.items():
            if j in y:
                work[k] = eliminate(y, x, j)


def swaps(order):
    """Outer swap first, as in Pivot.reorder."""
    xs, result = order.copy(), []
    for i in range(len(xs)):
        if i != xs[i]:
            j = xs.index(i)
            result.append((i, xs[i]))
            xs[j], xs[i] = xs[i], i
    assert xs == list(range(len(xs)))
    for i, j in result[::-1]:
        xs = [j if k == i else i if k == j else k for k in xs]
    assert xs == order and len(result) % 2 == 0
    return result


def check_product(steps):
    """Recover coefficients of the 77 factors from three sample values.

    Each factor is at most quadratic. Multiply on both sides including
    all repeated factors, without evaluating or dividing at a pivot.
    """
    factors = list(zip(*(minor_factors(t) for t in (5, 6, 7)), strict=True))
    assert len(factors) == 77
    total = (1,)
    for a, b, c in factors:
        q, r = divmod(c-2*b+a, 2)
        assert not r
        total = mul(total, trim([a, b-a-q, q]))
    assert len(total) == 113 and min(total) > 0
    left, right = (1,), (1,)
    for i, j, l, u in steps:
        left = mul(left, l[i])
        right = mul(right, u[j])
    assert (len(left), len(right)) == (65, 177)
    assert right == mul(left, tuple(-x for x in total))
    for t in range(2, 174):
        assert at(total, t-5) == prod(minor_factors(t))
        assert at(left, t-5) and (at(left, t-5)*at(right, t-5) > 0) == (t in (2, 4))


def certificate():
    original = matrix()
    steps = list(echelon(original))
    assert len(steps) == 168
    rows = [i for i, _, _, _ in steps]
    cols = [j for _, j, _, _ in steps]
    A, L, signs = [], [], {t: [] for t in range(2, 6)}
    for pos, (i, j, left, upper) in enumerate(steps):
        A.append({cols.index(k): p for k, p in original[i].items()})
        L.append(dict(sorted((rows.index(k), p) for k, p in left.items())))
        assert max(L[-1]) == pos
        # Multiply from scratch and compare the whole polynomial row.
        u = {}
        for k, p in L[-1].items():
            for l, q in A[k].items():
                u[l] = sub(u.get(l, ()), mul(p, tuple(-x for x in q)))
        u = {k: p for k, p in u.items() if p}
        assert u == {cols.index(k): p for k, p in upper.items()}
        assert min(u) == pos
        pair = mul(left[i], upper[j])
        assert stable(pair)
        for t in signs:
            if at(pair, t-5) < 0:
                signs[t].append(pos)

    check_product(steps)
    return swaps(rows), swaps(cols), A, L, signs


def render_row(xs):
    terms = [f"({k},[{','.join(map(str, p))}])" for k, p in xs.items()]
    line = '['+', '.join(terms)+']'
    return line if len(line) <= 100 else '['+',\n   '.join(terms)+']'


def render_list(xs):
    return fill(str(xs).replace(', ', ',').replace('),(', '), ('), width=96,
                subsequent_indent='   ', break_long_words=False)


def sources(rs, cs, A, L, signs):
    header = """import HasseEdgeTriangular

/-! Generated by check_edge_pivots.py --write. Coefficients start
with the constant term and use powers of t - 5. -/
namespace HasseCounting.Stack.Pivot
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

"""
    end = 'end HasseCounting.Stack.Pivot\n'
    data = [header]
    for name, seq in [('rowSwaps', rs), ('colSwaps', cs)]:
        data.append(f'def {name} : List (Fin 168 × Fin 168) :=\n  {render_list(seq)}\n\n')
    data.append('def direction (t : ℕ) (i : Fin 168) : ℤ :=\n  let neg : List ℕ :=\n    match t with\n')
    for t, neg in signs.items():
        case = t if t < 5 else '_'
        data.append(f'    | {case} => {neg}\n')
    data.append('  if i.val ∈ neg then -1 else 1\n\n')
    data.append('-- The matrix after both permutations, checked against machineRow.\n')
    data.append('def cached (i : Fin 168) : Sparse 168 :=\n  ([')
    data.append(',\n    '.join(render_row(x) for x in A))
    data.append('] : List (Sparse 168)).getD i.val []\n\n')
    yield 'HasseEdgePivotData.lean', ''.join(data)+end

    weights = [header]
    start = next(i for i, l in enumerate(L) if l != {i: (1,)})
    for i in range(start, len(L)):
        weights.append(f'private def l{i} : Sparse 168 :=\n  {render_row(L[i])}\n\n')
    weights.append('def lower (i : Fin 168) : Sparse 168 :=\n')
    weights.append(f'  if i.val < {start} then [(i,[1])] else\n    ([')
    weights.append(',\n      '.join(', '.join(f'l{i}' for i in range(lo, min(lo+12, len(L))))
                                   for lo in range(start, len(L), 12)))
    weights.append(f'] : List (Sparse 168)).getD (i.val - {start}) []\n\n')
    yield 'HasseEdgeWeights.lean', ''.join(weights)+end


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate both Lean data modules')
    args = parser.parse_args()
    rs, cs, A, L, signs = certificate()
    for name, src in sources(rs, cs, A, L, signs):
        path = Path(__file__).with_name(name)
        if args.write:
            path.write_text(src)
        assert path.read_text() == src, f'stale {name}'
    print(f"Matched {sum(map(len,A))} matrix entries, {sum(map(len,L))} weights, "
          f"{len(rs)} row and {len(cs)} column swaps. All 168 polynomial rows agree.")
    print(f"Negative pivot pairs at 2, 3, 4 and from 5 onwards: {list(map(len, signs.values()))}. "
          "Matched all 177 coefficients after clearing the lower product, "
          "and checked the 77 factors at 172 points.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
