"""Generate and run odd-field independent tapes with recursive rank-48 tiles.

Run with python3 -B. The instruction counts include constants and copies.
The rational cross-checks inside strip and all Python setup are outside them.
"""
from collections import Counter
from itertools import product
from math import prod
from random import Random

from check_cut_build import Tape, independent_reference, numeral, strip
from check_cut_fast import depth as tile_depth
from check_cut_padding import leaves, padded, wrap
from check_cut_pivot import depth
from check_cut_quotient import reference
from check_rank_scale import fifth, scale
from check_tiled import coefficients, multiply


def registers(tape, base, q, b):
    """No interning. Reserve the answer first. A new result starts after all old writes."""
    tape.put(0, base, 0)

    class Ref:
        __slots__ = ('i',)

        def __init__(self, i):
            self.i = i

        @staticmethod
        def literal(f):
            i = base+len(tape.ops)
            tape.emit(f, i)
            assert len(tape.ops)-(i-base) <= 6*b+1
            return Ref(i)

        def gate(self, op, other):
            if isinstance(other, int):
                z = other % q
                if not z:
                    return self if op == 1 else 0
                if op == 2 and z == 1:
                    return self
                other = Ref.literal(numeral(b, z))
            i = base+len(tape.ops)
            tape.put(0, i, 1)
            tape.put(2, i, self.i)
            tape.put(op, i, other.i)
            return Ref(i)

        def __add__(self, other):
            return self.gate(1, other)

        def __mul__(self, other):
            return self.gate(2, other)

        __radd__ = __add__
        __rmul__ = __mul__

        def __mod__(self, modulus):
            assert modulus == q
            return self

    return Ref


def grid(A, B, q, tensor, tape, stats):
    """One tile row. Split the contraction and the output columns at d."""
    d, s, e = len(A), len(B), len(B[0])
    levels = tile_depth(d)
    side = 4**levels
    out = [[0]*e for _ in range(d)]
    price = 48**levels*10000*(q.bit_length()+1)+3*d*d
    for k, j in product(range(0, s, d), range(0, e, d)):
        a = [[A[u][k+v] if u < d and v < d and k+v < s else 0
              for v in range(side)] for u in range(side)]
        b = [[B[k+u][j+v] if u < d and v < d and k+u < s and j+v < e else 0
              for v in range(side)] for u in range(side)]
        start = len(tape.ops)
        tile = multiply(a, b, q, tensor)
        for u, v in product(range(d), range(min(d, e-j))):
            out[u][j+v] += tile[u][v]
        emitted = len(tape.ops)-start
        assert emitted <= price
        stats.update(tiles=1, recursive=levels > 1, fringe=s-k < d or e-j < d,
                     padded_tiles=d < side, tile_gates=emitted)
    return out


def rate(p, b):
    grid_rate = fifth(4**14*(4*(10000*(b+1)+3))**5-1)+1
    return 6*(p+1)+2*grid_rate+6


def contract(n, s, t, cols, Ref, q, tensor, tape, stats):
    p, S = len(cols), len(s)+len(t)
    R = len(cols[0])
    assert all(len(c) == R for c in cols)
    if not R:
        stats['zero'] += 1
        return 0
    k = p//2
    d, e = R**k, R**(p-k)
    start = len(tape.ops)
    if S < d:
        def pair(x, y):
            v = Ref(x)*Ref(n+y)
            for c in cols:
                v *= sum(u[x]*w[y] for u, w in c)
            return v
        answer = sum(pair(x, y) for x, y in product(s, t))
        assert len(tape.ops)-start <= 3*S*S*(2+p*(2*R+1))
        stats['direct'] += 1
    else:
        def table(side, shore):
            first = [[prod((w[side][x] for w in key), start=Ref(side*n+x)) for x in shore]
                     for key in product(*cols[:k])]
            last = [[prod(w[side][x] for w in key) for key in product(*cols[k:])]
                    for x in shore]
            return grid(first, last, q, tensor, tape, stats)

        a, c = table(0, s), table(1, t)
        answer = sum(a[i][j]*c[i][j] for i, j in product(range(d), range(e)))
        stats['moments'] += 1
    assert len(tape.ops)-start <= S*scale(R, p)*rate(p, q.bit_length())
    return answer


def compile_free(raw, order, p, q, tensor, stats):
    """Only p independent roles. Each ancestor projection is shared by all descendants."""
    n, b, h = len(raw), q.bit_length(), depth(len(raw))
    assert p >= 3 and q > 2 and sorted(order) == list(range(n))
    adj = list(map(set, raw))
    inc = [set() for _ in raw]
    for x, row in enumerate(adj):
        assert x not in row
        for y in row:
            inc[y].add(x)
    base = (p+2)*n
    tape = Tape()
    Ref = registers(tape, base, q, b)
    r = 1

    def visit(vs, carry, level):
        nonlocal r
        if len(vs) < 2:
            return 0
        left, right = vs[:len(vs)//2], vs[len(vs)//2:]
        total = 0
        for s, t in ((left, right), (right, left)):
            source, target = set(s), set(t)
            rank, factors = strip(adj, s, t, q, b, stats)
            r = max(r, rank)
            child = [c.copy() for c in carry]
            across = [c.copy() for c in carry]
            for u, v in factors:
                U = {x: Ref.literal(u[x]) for x in s}
                V = {y: Ref.literal(v[y]) for y in t}
                for i in range(p):
                    offset = (i+2)*n
                    a = {x: sum(Ref(offset+z)*U[z] for z in sorted(adj[x] & source)) for x in s}
                    c = {y: sum(Ref(offset+z)*V[z] for z in sorted(inc[y] & target)) for y in vs}
                    across[i].extend(((a, V), (U, c)))
                    child[i].append((U, c))
            assert len(across[0]) <= (level+2)*r
            total += contract(n, s, t, across, Ref, q, tensor, tape, stats)
            total += visit(s, child, level+1)
        return total

    root = visit(tuple(order), [[] for _ in range(p)], 0)
    if root:
        tape.put(1, base, root.i)
    Q = sum(map(len, raw))*r+(n+1)*scale(r, p)
    C = 3+h*(2*(6*b+1)+12*p+9+2*(h+1)**p*rate(p, b))
    assert max(tape.dst) < base+len(tape.ops) <= base+Q*C
    stats.update(programs=1, gates=len(tape.ops), above_one=r > 1)
    return tape


def compare(code, rows, q, value, grad, stats):
    inputs = sum(rows, [])
    got, adj = code.run(inputs, q)
    assert got == value % q and adj == [x % q for x in grad]
    stats.update(sweeps=1, partials=len(adj), nonzero=bool(got), at_zero=sum(
        z == 0 and g != 0 for z, g in zip(inputs, adj, strict=True)))
    return adj


def signed(tensor, rng):
    from check_archive import c
    from check_cut_odd import screen, write

    n, p, stats = 5, 3, Counter()
    raw = [[y for y in range(n) if y != x] for x in range(n)]
    raw[1].extend([0, 3])
    order = [4, 0, 2, 1, 3]
    rows = [[1, -1, 1, 0, 1], [-1, 1, -1, 1, 1], [1, 1, 0, 1, -1],
            [1, -1, -1, 1, 1], [-1, 1, 1, 1, 1]]
    total, grad, pins = reference(raw, rows, stats)
    ext, anchor = padded(raw, order, p, stats)
    seq = order+[n+x for x in order]
    radius = n**(p+2)
    qs, _, _ = screen(c(2*radius+1))
    modulus, slots = 1, [0]*len(pins)
    for q in qs:
        src = compile_free(ext, seq, p, q, tensor, stats)
        full = wrap(n, p, anchor, src, leaves([(i,) for i in range(2, p+2)]))
        stats.update(joined=len(full.ops))
        adj = compare(full, rows, q, total, grad, stats)
        inv = pow(modulus, -1, q)
        for i, (x, g) in enumerate(zip(sum(rows, []), adj, strict=True)):
            slots[i] += modulus*((x*g+radius-slots[i])*inv % q)
        modulus *= q
        assert slots == [(x+radius) % modulus for x in pins]
    assert modulus > 2*radius and stats['negative'] and stats['at_zero'] and total
    write(rng, 19, radius.bit_length(), [v-radius for v in slots], pins)
    print('Fresh padded programs and signed recovery', dict(stats, total=total, radius=radius))


def main():
    tensor, rng, stats = coefficients(), Random(182981), Counter()
    for n, p in ((0, 3), (1, 3), (5, 3), (6, 4), (7, 5), (8, 3), (10, 12), (13, 16)):
        if n == 8:
            raw = [[y for y in range(n) if x % 4 != y % 4] for x in range(n)]
            seq = list(range(n))
        else:
            raw = [[y for y in range(n) if x != y and rng.randrange(4)] for x in range(n)]
            seq = rng.sample(range(n), n)
        if n >= 5:
            raw[0] += raw[0][:2]
        for q in (3, 17):
            code = compile_free(raw, seq, p, q, tensor, stats)
            for rows in ([[1]*n for _ in range(p+2)],
                         [[rng.randint(-2, 2) for x in raw] for i in range(p+2)]):
                compare(code, rows, q, *independent_reference(raw, rows), stats)
    print('Independent programs', dict(stats))
    assert all(stats[k] for k in ('direct', 'moments', 'recursive', 'fringe', 'padded_tiles',
                                  'above_one', 'drops', 'at_zero', 'nonzero'))
    signed(tensor, rng)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
