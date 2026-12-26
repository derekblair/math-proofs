"""Finite integer checks for the blocked rank-48 schedule, independent of Lean.

Read just the three coefficient literals. Use the earlier archive and path
builders for integration tests. Compare against untiled integer dot products
and direct assignment enumeration. All exponent tests use integer powers.
"""
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import factorial, prod
from pathlib import Path
from random import Random
import re

from check_archive import bank, c, check, recover, search
from check_measured import Arithmetic, decode, extend, leaf_sum, sieve, split_keys


def coefficients():
    path = Path(__file__).resolve().parents[2] / "lean/MathProofs/DyadicRank/Rank48.lean"
    source = path.read_text()
    tables = []
    for name, bits, bias in (("left", 3, 2), ("right", 2, 1), ("post", 5, 8)):
        line = source.split(f"def {name} ", 1)[1].splitlines()[1]
        packed = int(re.search(r"0x[0-9a-fA-F]+", line)[0], 16)
        tables.append([[(packed >> (bits*(16*r+i))) % (1 << bits) - bias
                        for i in range(16)] for r in range(48)])
    L, R, H = tables
    for a, b, z in product(range(16), repeat=3):
        expected = (a//4 == z//4 and a % 4 == b//4 and b % 4 == z % 4)
        assert sum(L[r][a]*R[r][b]*H[r][z] for r in range(48)) == 16*expected
    return L, R, list(zip(*H, strict=True))


def multiply(A, C, p, tensor):
    """Inputs and output are row-major squares of side a power of four."""
    n = len(A)
    if n == 1:
        return [[A[0][0]*C[0][0] % p]]
    d = n//4

    def split(X):
        return [[X[u*d+i][v*d+j] for i, j in product(range(d), repeat=2)]
                for u, v in product(range(4), repeat=2)]

    def mix(row, blocks, scale=1):
        nz = [(v, col) for v, col in zip(row, blocks, strict=True) if v]
        return [scale*sum(v*col[i] for v, col in nz) % p for i in range(d*d)]

    def rows(flat):
        return [flat[i:i+d] for i in range(0, len(flat), d)]

    L, R, H = tensor
    X, Y = split(A), split(C)
    parts = []
    for l, r in zip(L, R, strict=True):
        child = multiply(rows(mix(l, X)), rows(mix(r, Y)), p, tensor)
        parts.append([val for row in child for val in row])
    output = [mix(h, parts, pow(16, -1, p)) for h in H]
    return [[output[4*(i//d)+j//d][d*(i % d)+j % d] for j in range(n)] for i in range(n)]


@cache
def tile_cost(B, d):
    m = (c(d)+1)//2
    mul, add = 4*(B+1)*B, 2*(B+1)
    cost, transfers = mul, 3
    for i in range(m):
        terms = 2304*16**i
        cost = 48*cost + terms*(mul+add)
        transfers = 48*transfers + 6*terms
    assert cost + 72*16**m*(mul+add) == 48**m*(mul+72*(mul+add))
    cost += d*d*add
    transfers += 9*d*d
    assert transfers*(B+1) <= 5*cost
    assert cost**5 <= (73*(mul+add))**5*(4*d)**14
    return cost, transfers


def controller(n, S, lengths):
    """Supply the length-field width, check the maximum scan by carry out."""
    p = len(lengths)
    R = max([1]+lengths)
    L = n.bit_length() + R.bit_length()*(p+1)
    limit = 1 << L
    cost = 0

    def below(x, y):
        nonlocal cost
        assert 0 <= x < limit and 0 <= y < limit
        cost += L
        return x+(limit-1-y)+1 < limit

    r = 1
    for k in reversed(lengths):
        if below(r, k):
            r = k
    power = 1
    for _ in range(p//2):
        power = power*r % limit
        cost += 2*L*L
    lo, direct = below(S, r), below(S, power)
    side = (S if lo else r) if direct else power
    assert r == R and power == R**(p//2)
    assert (direct, side) == ((True, min(S, R)) if S < power else (False, power))
    assert cost == (p+2)*L+(p//2)*2*L*L
    return direct, side, cost


class Field:
    def __init__(self, n, q, b, alpha, tensor, stats):
        self.n, self.q, self.alpha = n, q, alpha
        self.p = q if q != 2 else next(x for x in bank(n+1) if x > n+16)
        self.B = max(b, c(search(n+18)))
        assert self.p <= 2**self.B
        self.op = 2*(self.B+1)*(2*self.B+1)
        self.tensor, self.stats = tensor, stats
        self.tiles = self.cols = self.moves = 0

    def grid(self, d, x, k, y, A, C):
        assert 0 < d <= self.n
        q, p = self.q, self.p
        m = 4**((c(d)+1)//2)
        out = [[0]*y for _ in range(x)]
        ct = 0
        for i, j, t in product(range(0, x, d), range(0, y, d), range(0, k, d)):
            a = [[A[i+u][t+v] % q if u < d and v < d and i+u < x and t+v < k else 0
                  for v in range(m)] for u in range(m)]
            z = [[C[t+u][j+v] % q if u < d and v < d and t+u < k and j+v < y else 0
                  for v in range(m)] for u in range(m)]
            key = ('binary' if q == 2 else 'odd', m)
            # Exercise every recursion depth in both fields. Use plain
            # padded products for further tests at expensive depths.
            if self.stats[key] < (32 if m <= 4 else 2):
                partial = multiply(a, z, p, self.tensor)
                self.stats[key] += 1
            else:
                partial = [[sum(f*g for f, g in zip(row, col, strict=True)) % p
                            for col in zip(*z, strict=True)] for row in a]
            for u, v in product(range(min(d, x-i)), range(min(d, y-j))):
                out[i+u][j+v] = (out[i+u][j+v] + partial[u][v] % q) % q
            ct += 1
        assert out == [[sum(A[i][h]*C[h][j] for h in range(k)) % q
                        for j in range(y)] for i in range(x)]
        assert ct == prod((s+d-1)//d for s in (x, k, y))
        cols, moves = tile_cost(self.B, d)
        self.tiles += ct
        self.cols += ct*cols
        self.moves += ct*moves
        self.stats['grids'] += 1
        self.stats['tiles'] += ct
        self.stats['empty'] += not ct
        self.stats['inner_blocks'] += k > d
        return out

    def cross(self, x, y, strips, u, v):
        p, S = len(strips), len(x)+len(y)
        R = max([1]+list(map(len, strips)))
        s, t = p//2, p-p//2
        direct, d, control = controller(self.n, S, list(map(len, strips)))
        self.stats['controllers'] += 1
        self.tiles = self.cols = self.moves = 0
        if p < 2 or S <= 1:
            f = Arithmetic(self.q)
            ans, kind = f.block(x, y, strips, u, v), 'scalar'
            ops = f.ops
        elif direct:
            kind = 'small' if S < R else 'middle'
            entries = [self.grid(d, len(x), len(strip), len(y),
                                 [[f[i] for f, _ in strip] for i in x],
                                 [[g[j] for j in y] for _, g in strip])
                       for strip in strips]
            ans = sum(u[i]*v[j]*prod(a[h][k] for a in entries)
                      for h, i in enumerate(x) for k, j in enumerate(y))
            ops = (p+3)*S*S
            assert self.tiles <= p*((S+d-1)//d)*((max(S, R)+d-1)//d)
        else:
            kind = 'paired'
            l, r = list(product(*strips[:s])), list(product(*strips[s:]))
            X, Y = len(l), len(r)

            def table(ids, weights, side):
                a = [[weights[i]*prod(z[side][i] for z in ix) for i in ids] for ix in l]
                z = [[prod(z[side][i] for z in ix) for ix in r] for i in ids]
                return self.grid(d, X, len(ids), Y, a, z)

            left, right = table(x, u, 0), table(y, v, 1)
            ans = sum(left[i][j]*right[i][j] for i in range(X) for j in range(Y))
            ops = (p+1)*S*(X+Y)+2*X*Y
            assert self.tiles <= 2*((S+d-1)//d)*((R**t+d-1)//d)
        self.stats[kind] += 1
        expected = sum(u[i]*v[j]*prod(sum(f[i]*g[j] for f, g in strip)
                                      for strip in strips) for i in x for j in y)
        assert (ans-expected) % self.q == 0
        cost = self.cols+ops*self.op
        transfers = self.moves+3*ops
        factor = 1+5*(1+(self.alpha+self.B)//(self.B+1))
        assert cost + transfers*(self.B+self.alpha+1) <= cost*factor
        # Use 48 <= 4^(14/5) and raise the resulting lower bound to the fifth power.
        assert cost**5 <= ((10*p+20)*S*(73*48+1)*self.op)**5 * R**(5*p-s)
        return ans % self.q, cost*factor+control


def signed_case(tensor, stats, graph, order, u, v, rows, alpha, inject, copies=False):
    n, p = len(order), len(rows)
    archive = []
    check(graph, list(order), alpha, archive)
    D = prod(x[2] for x in archive)
    rank = max([1]+[len(x[3][0]) for x in archive])
    A = [[int(j in row) for j in range(n)] for row in graph]
    radius = (2*n)**(2+p)
    qs = [q for q in bank(n) if D % q][:c(2*radius+1)]
    assert len(qs) == c(2*radius+1)
    b = c(max(qs, default=1))
    residues = []
    for q in qs:
        edge = decode(graph, archive, q, b, alpha, rank, stats)
        field = Field(n, q, b, alpha, tensor, stats)

        def leaf(zs):
            paths = [extend(A, A, edge, edge, z, order, q) for z in zs]
            val = fee = 0
            for x, y in edge:
                term, price = field.cross(x, y, [a[x, y] for _, a, _ in paths], u, v)
                val += term
                fee += price
            assert val % q == sum(u[i]*v[j]*prod(B[i][j] for B, _, _ in paths)
                                  for i, j in permutations(order, 2)) % q
            stats['leaves'] += 1
            return val % q, fee

        if inject:
            start = stats['leaves']
            value, _, _ = sieve(rows, leaf, q, b, n)
            assert stats['leaves']-start == leaf_sum(p, lambda _: 1) == factorial(p)
        else:
            value, _ = leaf(rows)
        residues.append(value)
    total = recover(radius, qs, residues)
    tuples = permutations(order, 2+p) if inject else product(order, repeat=2+p)
    expected = sum(u[i]*v[j]*prod(z[k]*A[i][k]*A[k][j] for k, z in zip(ks, rows, strict=True))
                   for i, j, *ks in tuples if i != j)
    assert total == expected
    stats['injections' if inject else 'paths'] += 1
    stats['negative'] += total < 0
    if copies:
        images = {frozenset(tuple(sorted((x, k))) for x in (i, j) for k in ks)
                  for i, j, *ks in permutations(order, p+2) if all(A[i][k]*A[k][j] for k in ks)}
        assert divmod(abs(total), 2*factorial(p)) == (len(images), 0)
        stats['edge_sets'] += len(images)


def main():
    tensor, stats, rng = coefficients(), Counter(tensor=16**3), Random(18239)

    def row(n):
        return [rng.randint(-2, 2) for _ in range(n)]

    for p, R in product(range(13), (1, 2, 3, 16, 31)):
        power = R**(p//2)
        for S in sorted({0, 1, R-1, R, power-1, power, power+1}):
            controller(S, S, [R]*p)
            stats['boundary'] += 1
    for q in (2, 3, 17):
        field = Field(16, q, 5, 31, tensor, stats)
        for d, k in product((1, 2, 3, 4, 5, 8, 16), (0, 1, 3, 9, 17)):
            x, y = 3, 5
            field.grid(d, x, k, y, [row(k) for _ in range(x)], [row(y) for _ in range(k)])
        for S, p, R in product((2, 3, 4, 6, 9), range(2, 6), range(1, 5)):
            x, y = tuple(range(S//2)), tuple(range(S//2, S))
            strips = [[(row(S), row(S)) for _ in range(R if i == 0 else rng.randint(1, R))]
                      for i in range(p)]
            field.cross(x, y, strips, row(S), row(S))
            strips[-1] = []
            field.cross(x, y, strips, row(S), row(S))
    for n in range(7):
        order = tuple(rng.sample(range(n), n))
        graph = [[j for j in order if j != i and rng.randrange(3) for _ in range(1+rng.randrange(2))]
                 for i in range(n)]
        for p in range(5):
            u, v, rows = row(n), row(n), [row(n) for _ in range(p)]
            signed_case(tensor, stats, graph, order, u, v, rows, 0, False)
            if p < 4:
                signed_case(tensor, stats, graph, order, u, v, rows, 16, True)
    directed = [[3, 4], [4], [3], [1], [2], []]
    signed_case(tensor, stats, directed, tuple(range(6)), row(6), row(6), [row(6), row(6)], 16, False)
    for p in (3, 4):
        graph = [[j for j in range(6) if i != j] for i in range(6)]
        signed_case(tensor, stats, graph, tuple(range(6)), [1]*6, [1]*6, [[1]*6]*p, 64, True, True)
    assert all(stats[key] for key in ('binary_primes', 'inner_blocks', 'empty', 'negative',
                                      'scalar', 'small', 'middle', 'paired', 'edge_sets', 'negative_words'))
    print("tiled", stats)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
