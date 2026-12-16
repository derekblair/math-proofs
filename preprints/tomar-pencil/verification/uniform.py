"""Uniform arrays. Read the complete local support lists from uniform_local.cpp.

All calculations use F_3. No external classifier or SAT solver is used.
"""
from collections import Counter, defaultdict
from itertools import product
import sys

from uniform_finish import finish

F = range(3)
CELLS = list(product(F, repeat=2))


def forms(u, i):
    return u, i, (i + u) % 3, (i - u) % 3


def read_support(path):
    data = defaultdict(list)
    with open(path) as src:
        for line in src:
            s, key = map(int, line.split())
            assert 0 <= s < 65536 and 0 <= key < 3**12
            data[s].append(tuple(key // 3**i % 3 for i in reversed(range(12))))
    assert len(data) == 793 and sum(map(len, data.values())) == 22977
    return dict(data)


def bit(x, j):
    return 1 if (x >> j) & 1 else -1


def decode(word, flips):
    # Common signs at i=0 were normalized in each of the two rows.
    return tuple((flips[u] * (1 if i == 0 else bit(word, 2*u+i-1)),
                  1, bit(word, 4+3*u+i), bit(word, 10+3*u+i))
                 for u in range(2) for i in F)


def encode(signs):
    word = 0
    for j, (a, b, c, d) in enumerate(signs):
        if j % 3 == 0:
            first = a*b
        elif a*b == first:
            word |= 1 << (j - j//3 - 1)
        word |= (b == c) << (4+j)
        word |= (b == d) << (10+j)
    return word


def position(direction, h):
    """Change quotient coordinates to u'=p_D-h, i'=p_E.

    The new third direction vanishes at (p_D,p_E)=(1,2), the fourth
    at (1,1). The factors multiply both the quotient and inner digits,
    preserving the slope labels on all three side columns.
    """
    other = next(d for d in range(4) if d != direction)
    values = [forms(u, i) for u, i in CELLS]
    by_pair = {(p[direction], p[other]): j for j, p in enumerate(values)}
    w = values[by_pair[1, 2]].index(0)
    x = values[by_pair[1, 1]].index(0)
    order = direction, other, w, x
    assert len(set(order)) == 4
    factors = (1, 1, values[by_pair[0, 1]][w], values[by_pair[0, 1]][x])
    for p in values:
        assert forms(p[direction], p[other]) == tuple(
            f*p[d] % 3 for d, f in zip(order, factors))
    loc = [by_pair[(u+h) % 3, i] for u in (1, 2) for i in F]
    return order, loc, factors


PLACES = [position(d, h) for d in range(4) for h in F]


def restriction(signs, place):
    order, loc, _ = place
    return tuple(tuple(signs[k][d] for d in order) for k in loc)


def compatible_signs(data):
    # First glue the three parallel slices in the original coordinates.
    adjacent = defaultdict(set)
    for s in data:
        for flips in product((1, -1), repeat=2):
            cells = decode(s, flips)
            assert encode(cells) == s
            adjacent[cells[:3]].add(cells[3:])
    grids = [a+b+c for a in list(adjacent) for b in adjacent[a]
             for c in adjacent[b] if a in adjacent[c]]
    counts = [len(grids)]
    for place in PLACES[3:]:
        grids = [s for s in grids if encode(restriction(s, place)) in data]
        counts.append(len(grids))
    print("Compatible sign arrays", counts)
    assert counts == [6272, 1093, 721, 655, 496, 433, 370, 307, 244, 181]
    return sorted(grids)


def unit(n, i):
    return tuple(int(i == j) for j in range(n))


def plus(v, k, w):
    return tuple((x+k*y) % 3 for x, y in zip(v, w))


def dot(v, w):
    return sum(x*y for x, y in zip(v, w)) % 3


def basis(rows):
    """Map pivot positions to a reduced row basis."""
    pivots = {}
    for row in rows:
        r = reduce_mod(row, pivots)
        if not any(r):
            continue
        j = next(i for i, a in enumerate(r) if a)
        if r[j] == 2:
            r = plus(r, 1, r)
        for i, v in pivots.items():
            if v[j]:
                pivots[i] = plus(v, -v[j], r)
        pivots[j] = r
    return pivots


def reduce_mod(row, pivots):
    for i, v in pivots.items():
        if row[i]:
            row = plus(row, -row[i], v)
    return row


def nullspace(pivots, n):
    # Ignore the possible final augmented coordinate.
    for i in range(n):
        if i not in pivots:
            yield tuple((-pivots[j][i]) % 3 if j in pivots else int(j == i)
                        for j in range(n))


def linear(weights, vectors):
    return tuple(dot(weights, col) for col in zip(*vectors))


def offsets(signs, digits):
    # Eliminate the first two inner digits by rechoosing the local
    # origins. The result is the two translations on columns W and X.
    return tuple((r[c] - s[c]*(s[1]*r[1] + (c-1)*s[0]*r[0])) % 3
                 for s, r in zip(signs, digits) for c in (2, 3))


def local_shift(x):
    return [(x[u-1], *(x[2+c]+x[5]*(i+c*u) for c in F))
            for u in (1, 2) for i in F]


def global_shift(x):
    return [tuple(x[d]+x[4]*j for d, j in enumerate(forms(u, i))) for u, i in CELLS]


def project(signs, place, data):
    order, loc, factors = place
    local = restriction(signs, place)
    code = encode(local)
    # U sign flips and a local overall sign do not affect the span of
    # the translation shifts. Reduce both the received keys and the
    # projected offsets in the same basis.
    shifts = basis(offsets(local, local_shift(unit(6, i))) for i in range(6))
    allowed = {reduce_mod(q, shifts) for q in data[code]}
    assert len(allowed) == len(data[code])
    matrix = []
    for i in range(18):
        raw = [(0, 0, int(i == 2*j), int(i == 2*j+1)) for j in loc]
        digits = [tuple(r[d]*f for d, f in zip(order, factors)) for r in raw]
        matrix.append(reduce_mod(offsets(local, digits), shifts))
    return matrix, allowed


def combine(signs, data):
    # Every linear equation constant on a local list is necessary.
    # Use all those equations, then test actual membership as well.
    systems = [project(signs, place, data) for place in PLACES]
    equations = []
    for matrix, allowed in systems:
        y = min(allowed)
        differences = basis(plus(x, -1, y) for x in allowed)
        for normal in nullspace(differences, 12):
            equations.append(tuple(dot(row, normal) for row in matrix) + (dot(y, normal),))
    pivots = basis(equations)
    if 18 in pivots:
        return "inconsistent", []
    origin = tuple(pivots[j][18] if j in pivots else 0 for j in range(18))
    # Four intercept changes and a common change of slope are global
    # relabelings. Check they preserve the projection at every anchor.
    shifts = basis(offsets(signs, global_shift(unit(5, i))) for i in range(5))
    for x, (matrix, _) in product(shifts.values(), systems):
        assert not any(linear(x, matrix))
    free = basis(reduce_mod(v, shifts) for v in nullspace(pivots, 18))
    assert len(free) == 18 - len(pivots) - len(shifts)
    out = []
    for coeff in product(F, repeat=len(free)):
        q = origin
        for value, vector in zip(coeff, free.values()):
            q = plus(q, value, vector)
        if all(linear(q, matrix) in allowed for matrix, allowed in systems):
            out.append(q)
    return (len(pivots), len(shifts), len(free)), out


def main(path):
    data = read_support(path)
    ranks = Counter()
    cases = []
    for s in compatible_signs(data):
        kind, accepted = combine(s, data)
        ranks[kind] += 1
        for q in accepted:
            assert all(a == 1 for row in s for a in row)
            cases.append(q)
    print("Ranks (equations, shifts, remaining)", ranks)
    print("Translations", [''.join(map(str, q)) for q in sorted(cases)])
    normal = {tuple(t*v % 3 for u, i in CELLS for v in (i-u, -i-u)) for t in F}
    assert len(cases) == 3 and set(cases) == normal
    for q in sorted(cases):
        finish(q)


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without optimization so every assertion is checked.")
    main(sys.argv[1])
