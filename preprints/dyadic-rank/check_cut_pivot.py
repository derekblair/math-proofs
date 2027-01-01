"""Check sparse modular row selection and its field schedule with python3 -B.

The dense reference performs ordinary elimination over fractions or a
prime field. The tested route uses only the active support columns at
each batch. Counting assumes shared tables, free sorting and routing,
and unit-cost field operations, including division.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random


def depth(n):
    return max(0, n - 1).bit_length()


def rank(rows, cols, q=None):
    a = [[int(y in row) for y in cols] for row in rows]
    if q is None:
        a = [list(map(Fraction, row)) for row in a]
    k = 0
    for j in range(len(cols)):
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[k], a[i] = a[i], a[k]
        v = a[k][j]
        for i in range(k + 1, len(a)):
            if a[i][j]:
                b = [v * x - a[i][j] * y for x, y in zip(a[i], a[k])]
                a[i] = [x % q for x in b] if q else b
        k += 1
    return k


def scan(rows, q, stats):
    d = len(rows)
    active = sorted(set().union(*rows))
    P = [[int(x == y) for y in range(d)] for x in range(d)]
    cost = d * d
    steps = []
    for j in active:
        hits = [i for i, row in enumerate(rows) if j in row]
        cost += d
        v = [sum(row[k] for k in hits) % q for row in P]
        cost += d * len(hits)
        nz = [x for x in range(d) if v[x]]
        cost += d
        if nz:
            i = nz[0]
            u = [x * pow(v[i], -1, q) % q for x in P[i]]
            cost += d
            steps.append((i, j, u))
            P = [[(x - t * y) % q for x, y in zip(row, u)] for row, t in zip(P, v)]
            cost += 2 * d * d
    mass = sum(map(len, rows))
    assert cost == d*d + 2*d*len(active) + d*mass + len(steps)*(d + 2*d*d)
    assert cost <= 3*d*mass + 4*d**3
    assert all(sum(c for c, row in zip(p, rows) if j in row) % q == 0
               for p in P for j in active)
    assert len({i for i, _, _ in steps}) == len(steps) == rank(rows, active, q)
    stats.update(scans=1, steps=len(steps), zero_columns=len(active)-len(steps))
    return steps, cost


def factor(rows, cols, q, r, stats):
    m = len(rows)

    def room(ids):
        return 6*r*sum(len(rows[i]) for i in ids) + 16*r*r*len(ids)

    def tree(ids, h):
        if h:
            mid = len(ids) // 2
            a, ca = tree(ids[:mid], h-1)
            b, cb = tree(ids[mid:], h-1)
            pool, work = a+b, ca+cb
        else:
            assert len(ids) <= 1
            pool, work = ids, 0
        assert len(pool) <= 2*r
        steps, fee = scan([rows[i] for i in pool], q, stats)
        keep = sorted(pool[i] for i, _, _ in steps)
        assert len(keep) == rank([rows[i] for i in ids], cols, q) <= r
        assert work + fee <= (h+1)*room(ids)
        return keep, work + fee

    ids = list(range(m))
    basis, cost = tree(ids, depth(m))
    right = [rows[i] for i in basis]
    k = len(right)
    tape, fee = scan(right, q, stats)
    replay = 0
    for row in rows:
        c = [0]*k
        replay += k
        for _, j, norm in tape:
            estimate = sum(x*(j in b) for x, b in zip(c, right))
            error = (int(j in row) - estimate) % q
            replay += 3*k + 2
            c = [(x + error*y) % q for x, y in zip(c, norm)]
            replay += 2*k
        for y in cols:
            assert sum(x for x, b in zip(c, right) if y in b) % q == int(y in row)
    assert replay == m*(k+len(tape)*(5*k+2)) <= m*8*r*r
    total = cost + fee + replay
    assert total <= (depth(m)+2)*room(ids) + m*8*r*r
    charge = total + (m+len(cols))*k
    stats.update(cuts=1, empty=k == 0, entries=m*len(cols), charges=charge)
    return k, charge


def cuts(vs, h):
    if h:
        mid = len(vs)//2
        a, b = vs[:mid], vs[mid:]
        yield a, b
        yield b, a
        yield from cuts(a, h-1)
        yield from cuts(b, h-1)


def host(raw, order, q, stats):
    n = len(raw)
    e = sum(map(len, raw))
    h = depth(n)
    blocks = []
    for s, t in cuts(order, h):
        rows = [set(raw[i]).intersection(t) for i in sorted(s)]
        blocks.append((rows, t, rank(rows, t)))
    r = max([1]+[a for _, _, a in blocks])
    charge = mass = 0
    for rows, t, a in blocks:
        k, c = factor(rows, t, q, r, stats)
        assert k <= a
        stats.update(drops=k < a)
        charge += c
        mass += sum(map(len, rows))
    probe = 6*(h+2)
    row = 16*(h+2)+8
    assert mass == sum(len(set(ns)-{i}) for i, ns in enumerate(raw)) <= e
    assert charge <= probe*r*mass + (row*r*r+2*r)*n*h
    # r² is already enough in place of the rounded exponent for p >= 3.
    assert charge <= (e*r+(n+1)*r*r)*(probe+(row+2)*h)
    stats.update(hosts=1)


def main():
    small = Counter()
    for m, n in product(range(4), repeat=2):
        for bits in range(1 << (m*n)):
            rows = [{y for y in range(n) if bits >> (i*n+y) & 1} for i in range(m)]
            r = rank(rows, range(n))
            for q in (2, 3, 5):
                k, _ = factor(rows, range(n), q, max(1, r), small)
                assert k <= r
                small.update(drops=k < r)
    print("All binary rectangles up to 3 by 3 over 2, 3, 5", dict(small))

    rng = Random(18294)
    full = Counter()
    for n, density in product(range(18), (0, 12, 47, 100)):
        raw = [[j for j in range(n) if rng.randrange(100) < density] for _ in range(n)]
        for ns in raw:
            ns.extend(ns[::3])
            rng.shuffle(ns)
        order = list(range(n))
        rng.shuffle(order)
        for q in (2, 3, 5, 17):
            host(raw, order, q, full)
    for q in (3, 5):
        # All ones minus the identity on each root rectangle.
        m = q+1
        raw = [[j for j in range(2*m) if i % m != j % m] for i in range(2*m)]
        before = full["drops"]
        host(raw, list(range(2*m)), q, full)
        assert full["drops"] >= before + 2
    print("Directed host runs with repeats, loops and rank drops", dict(full))


if __name__ == "__main__":
    main()
