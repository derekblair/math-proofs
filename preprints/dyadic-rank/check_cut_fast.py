"""Check odd-prime dual moments and integer price inequalities with python3 -B.

Use the rank-48 coefficients and square recursion from check_tiled. Compare
against explicit dot products, rectangular sums and literal injections.
No program generation, interning or physical traffic is measured here.
"""
from collections import Counter
from itertools import permutations, product
from math import prod
from random import Random
from typing import NamedTuple

from check_rank_scale import fifth, scale
from check_tiled import coefficients, multiply


class Jet(NamedTuple):
    value: int
    mark: int

    def __add__(self, y):
        if isinstance(y, int):
            return Jet(self.value+y, self.mark)
        return Jet(self.value+y.value, self.mark+y.mark)

    __radd__ = __add__

    def __mul__(self, y):
        if isinstance(y, int):
            return Jet(self.value*y, self.mark*y)
        return Jet(self.value*y.value, self.value*y.mark+self.mark*y.value)

    __rmul__ = __mul__

    def __mod__(self, q):
        return Jet(self.value % q, self.mark % q)


ZERO, ONE = Jet(0, 0), Jet(1, 0)


def depth(d):
    return ((d-1).bit_length()+1)//2


def grid(A, B, x, z, y, d, q, tensor, stats):
    m = depth(d)
    side = 4**m
    assert 1 <= d <= side < 4*d

    def tile(M, i0, j0, rows, cols):
        return [[M[i0+i][j0+j] if i < d and j < d and i0+i < rows and j0+j < cols else ZERO
                 for j in range(side)] for i in range(side)]

    C = [[ZERO]*y for _ in range(x)]
    starts = [range(0, length, d) for length in (x, z, y)]
    for i, k, j in product(*starts):
        t = multiply(tile(A, i, k, x, z), tile(B, k, j, z, y), q, tensor)
        for u in range(min(x-i, d)):
            for v in range(min(y-j, d)):
                C[i+u][j+v] = (C[i+u][j+v]+t[u][v]) % q
        stats.update(tiles=1, enlarged=d < side, recursive=m >= 2,
                     fringe=i+d > x or k+d > z or j+d > y)
    for i, j in product(range(x), range(y)):
        value = sum(A[i][k].value*B[k][j].value for k in range(z))
        mark = sum(A[i][k].value*B[k][j].mark+A[i][k].mark*B[k][j].value for k in range(z))
        assert C[i][j] == (value % q, mark % q)
    stats.update(grids=1, entries=x*y, empty=0 in (x, z, y))
    return C


def rectangle(p, R, weights, strips, q, tensor, stats):
    k = p//2
    d, e = R**k, R**(p-k)
    assert len(strips) <= p and all(len(w) <= R for w in strips)
    first = list(product(*strips[:k]))
    last = list(product(*strips[k:]))
    assert len(first) <= d and len(last) <= e

    def table(side, row):
        def feature(i, factors):
            return prod((f[side][i] for f in factors), start=ONE)
        A = [[a*feature(i, factors) % q for i, a in enumerate(row)] for factors in first]
        B = [[feature(i, factors) % q for factors in last] for i in range(len(row))]
        return grid(A, B, len(first), len(row), len(last), d, q, tensor, stats)

    u, v = weights
    a, b = table(0, u), table(1, v)
    got = sum((a[i][j]*b[i][j] for i in range(len(first)) for j in range(len(last))), ZERO) % q
    direct = ZERO
    for x, y in product(range(len(u)), range(len(v))):
        term = u[x]*v[y]
        for strip in strips:
            term *= sum((left[x]*right[y] for left, right in strip), ZERO)
        direct += term
    assert got == direct % q
    stats.update(rectangles=1, shorter=len(strips) < p, below_split=len(strips) < k,
                 marked=bool(got.mark), zero_strip=not all(strips))
    return got


def collisions(p, q, draw, tensor, stats):
    # The first arc of each two-step path depends only on middle parity.
    # This gives two terms per strip, including after role collisions.
    n = p+1
    left = [[1, 0, 1], [1, 1, 0]]
    right = [[1, int(i % 3 != 0), int(i != 0), int(i % 2 == 0)] for i in range(n)]
    u, v = [draw() for _ in range(3)], [draw() for _ in range(4)]
    rows = [[draw() for _ in range(n)] for _ in range(p)]

    def strip(row):
        return [(left[j], [sum((right[i][y]*row[i] for i in range(j, n, 2)), ZERO) % q
                           for y in range(4)]) for j in range(2)]

    def sieve(rows, kept):
        if not rows:
            stats.update(leaves=1, shortened_leaves=len(kept) < p, before_split=len(kept) < p//2)
            return rectangle(p, 2, (u, v), kept, q, tensor, stats)
        head, *tail = rows
        ans = sieve(tail, kept+[strip(head)])
        for i, row in enumerate(tail):
            merged = [x*y % q for x, y in zip(head, row, strict=True)]
            ans += -1*sieve(tail[:i]+[merged]+tail[i+1:], kept)
        return ans % q

    result = sieve(rows, [])
    direct = ZERO
    for x, y in product(range(3), range(4)):
        allowed = [i for i in range(n) if left[i % 2][x] and right[i][y]]
        for images in permutations(allowed, p):
            term = u[x]*v[y]
            for j, z in enumerate(images):
                term *= rows[j][z]
            direct += term
            stats["injections"] += 1
    assert result == direct % q
    stats.update(sieves=1, marked_sieves=bool(result.mark))


def bounds():
    stats = Counter()
    ranks = sorted({4**i+j for i in range(9) for j in (-1, 0, 1)}-{0})
    for b in (2, 3, 17, 64):
        cost = 1
        for m in range(74):
            assert cost+625*(b+1)*16**m == 48**m*(1+625*(b+1))
            assert cost <= 48**m*(10000*(b+1))
            child = 16**m*128*(b+1)+cost
            cost = 48*cost+20000*(b+1)*16**m
            assert 48*child+16**(m+1)*192*(b+1) <= cost
            stats["square_steps"] += 1
        fifth_power = (4*(10000*(b+1)+2))**5*4**14
        rate = fifth(fifth_power-1)+1
        assert (rate-1)**5 < fifth_power <= rate**5
        for p, R in product(range(3, 19), ranks):
            d, e, T = R**(p//2), R**(p-p//2), scale(R, p)
            assert max(d*R, e) <= T
            tile = 48**depth(d)*(10000*(b+1))+2*d*d
            assert tile**5 <= 4**14*(10000*(b+1)+2)**5*d**14
            for s in {0, d-1, d, d+1, 2*d+1}:
                if s < d:
                    assert (s+1)*R <= T
                    stats["short"] += 1
                else:
                    g = ((s+d-1)//d)*((e+d-1)//d)*tile+1
                    assert g <= s*T*rate+1
                    assert s*(d+e)*(p+2)+2*g+1+d*(2+2*e) <= (s+1)*T*(4*p+10+2*rate)
                    stats["paired"] += 1
    print("Integer bounds:", dict(stats))


def main():
    rng, stats, tensor = Random(9318248), Counter(), coefficients()
    for q in (3, 5, 17, 257):
        def draw():
            return Jet(rng.randrange(q), rng.randrange(q))

        for p in (3, 4, 5):
            collisions(p, q, draw, tensor, stats)
        for p, R, widths in ((3, 1, []), (3, 3, [2, 1, 3]), (3, 4, [4, 0, 2]),
                             (3, 5, [5, 2]), (4, 2, [0]), (5, 2, [2, 1, 2, 2]),
                             (6, 2, [1]), (6, 2, [2]*6), (7, 1, [1]*7)):
            u, v = [draw() for _ in range(3)], [draw() for _ in range(5)]
            strips = [[([draw() for _ in u], [draw() for _ in v]) for _ in range(w)] for w in widths]
            rectangle(p, R, (u, v), strips, q, tensor, stats)
    assert all(stats[k] for k in ("marked_sieves", "below_split", "empty", "recursive", "fringe"))
    print("Dual rank-48 moments:", dict(stats))
    bounds()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
