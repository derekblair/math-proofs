"""Screen rational row bases, compile hybrid programs and test rank charges.

Python 3.10+, assertions enabled. The row order here is a test choice.
The costs tested exclude basis discovery, code generation and allocation.
"""
from collections import Counter
from fractions import Fraction
from itertools import chain
from math import isqrt, prod
from random import Random

from check_cut_program import cases, compile_cut, verify
from check_stored_jet import cuts


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def residual(x, c, y):
    return [a-c*b for a, b in zip(x, y, strict=True)]


def rational(adj, s, t):
    """Gram-Schmidt on exact rows. Keep each orthogonal row in basis coordinates."""
    rows = [[Fraction(int(y in adj[x])) for y in t] for x in s]
    basis, orth, coords, norms, vectors = [], [], [], [], {}
    for x, row in zip(s, rows, strict=True):
        w = row
        v = [Fraction(0)]*len(s)
        for a, u, h in zip(orth, coords, norms, strict=True):
            c = dot(w, a)/h
            w = residual(w, c, a)
            v = residual(v, -c, u)
        if any(w):
            unit = [Fraction(i == len(basis)) for i in range(len(s))]
            coords.append(residual(unit, 1, v))
            basis.append(row)
            orth.append(w)
            norms.append(dot(w, w))
            v = unit
        vectors[x] = v
    det = prod(norms, start=Fraction(1))
    assert det.denominator == 1 and det > 0
    for x, row in zip(s, rows, strict=True):
        for j, value in enumerate(row):
            assert sum(vectors[x][i]*a[j] for i, a in enumerate(basis)) == value
        assert all(det % a.denominator == 0 for a in vectors[x])
    return int(det), [({x: vectors[x][i] for x in s}, dict(zip(t, w, strict=True)))
                      for i, w in enumerate(basis)]


def residue(bases, q):
    def column(v):
        return {x: z.numerator*pow(z.denominator, -1, q) % q for x, z in v.items()}
    return {st: [(column(u), column(v)) for u, v in w] for st, w in bases.items()}


def scale(r, p):
    value = r**(5*p-p//2)
    lo, hi = 0, r**p
    while hi > lo+1:
        mid = (lo+hi)//2
        if mid**5 < value:
            lo = mid
        else:
            hi = mid
    assert lo**5 < value <= hi**5
    return hi


def volume(s, p, r):
    return min(r**p, (s+1)*r)


def check_load(raw, order, p, bases, b, stats):
    n, e = len(raw), sum(map(len, raw))
    d = (max(n, 1)-1).bit_length()
    r = max([1]+[len(w) for w in bases.values()])
    h, mult = 0, 1
    for j in range(p):
        h, mult = 2*h+1, (j+1)*mult+j+4
    unit = 4*b+1+h+3
    degree = [(1+len(set(raw[x]))+sum(x in row for row in raw))*unit for x in order]
    assert sum(degree) <= (n+2*e)*unit
    D = (d+2)*r
    T = scale(r, p)
    H = (d+2)**p*T
    coarse = 1

    def visit(vs, prices, k, depth):
        nonlocal coarse
        assert k+(depth+1)*r+1 <= D
        if not depth:
            assert len(vs) <= 1
            return 1, 1
        m = len(vs)//2
        s, t = vs[:m], vs[m:]
        load = spend = 3
        for x, y, fees in ((s, t, prices[:m]), (t, s, prices[m:])):
            i = len(bases.get((x, y), ()))
            size = k+2*i+1
            assert size <= D
            if H < (len(vs)+1)*D:
                coarse = max(coarse, i)
            l, z = visit(x, fees, k+i, depth-1)
            v = (len(vs)+1)*volume(len(vs), p, size)
            load += l+v
            spend += z+sum(prices)*p*size+v*(4*p+10)
        assert spend <= 2*depth*sum(prices)*p*D+load*(4*p+10)
        ceiling = volume(n, p, D)
        assert load+5*ceiling <= (2*depth*len(vs)+6*2**depth)*ceiling
        return load, spend

    load, spend = visit(order, degree, 0, d)
    stretch = (2*d+12)*(d+2)**p
    Q = e*r+(n+1)*T
    B = e*r+(n+1)*volume(n, p, r)
    C = (4*d*p*(d+2)*unit+stretch*(4*p+10)+1)*mult+2
    length = (spend+1)*mult+2
    assert load <= (n+1)*volume(n, p, r)*stretch
    assert (n+2*e)*r <= 2*B and length <= B*C
    if p >= 3:
        if coarse**p <= T:
            assert load <= (n+1)*T*stretch
        if load <= Q*stretch:
            assert length <= Q*C
        stats.update(tests=1, coarse=coarse**p <= T, sufficient=load <= Q*stretch,
                     larger=B > Q, large_rank=(n+1)*r <= T)
    return length


def boundary():
    # Size-only stress tests for a rank-r matching between halves, padded
    # by isolates. Every descendant has zero sibling rank.
    failed = []
    for j in range(1, 121):
        r, d = 2**(5*j), 10*j+3
        n = 2**d
        T = 2**(14*j)
        assert T**5 == r**14
        Q = 2*r*r+(n+1)*T
        cap = Q*(2*d+12)*(d+2)**3
        root = 2*(n+1)*volume(n, 3, 2*r+1)
        if root > cap:
            failed.append(j)
    assert failed and failed[-1] == 120
    print("Padded matching, root alone exceeds test:", len(failed), "first j", failed[0])


def main():
    rng, stats = Random(182093), Counter()
    primes = (2, 3, 5, 17, 257, 65537, 101, 103)
    assert all(all(q % i for i in range(2, isqrt(q)+1)) for q in primes)
    # The fourth row uses half the sum of the first three on the root cut.
    fractional = [[5, 6], [4, 6], [4, 5], [4, 5, 6], [0, 1], [0, 1], [0, 1], []]
    for raw, order in chain(cases(rng), [(fractional, tuple(range(8)))]):
        n = len(raw)
        for row in raw:
            row.extend(row[::2])
        adj = list(map(set, raw))
        tables = {st: rational(adj, *st) for st in cuts(order)}
        avoidance = prod(det for det, _ in tables.values())
        bases = {st: w for st, (_, w) in tables.items()}
        good = [q for q in primes if avoidance % q]
        stats.update(hosts=1, excluded=len(primes)-len(good),
                     fractions=sum(z.denominator > 1 for a in bases.values()
                                   for u, _ in a for z in u.values()))
        for p in range(1, 5):
            limit = check_load(raw, order, p, bases, 17, stats)
            programs = []
            modulus = 1
            for q in good:
                code = compile_cut(adj, order, residue(bases, q), q, p, stats, hybrid=True)
                assert len(code) <= limit
                programs.append((q, code))
                modulus *= q
                if modulus > 2*(2*n)**(p+2):
                    break
            for rows in ([[rng.randint(-2, 2) for _ in order] for _ in range(p+2)],
                         [[1]*n]*(p+2)):
                verify(raw, p, rows, programs, stats)
    print("Screened hybrid:", dict(stats))
    assert all(stats[k] for k in ("direct", "expanded", "negative", "excluded", "fractions",
                                  "larger", "sufficient"))
    boundary()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
