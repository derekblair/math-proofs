"""Bounded checks of the explicit per-field block compiler. Run with python3 -B.

Test both fixed-width expansion and a local choice between expansion and
pair evaluation. Use sparse support pivots, padded auxiliary rows and a
separate numbered tape for each prime. Count all instructions including
dead padding. The oracles use permutations or unit-weight pair counts.
"""
from array import array
from collections import Counter
from itertools import product
from math import comb, factorial, perm
from random import Random

from check_cut_chain import accepts
from check_cut_guard import guard
from check_cut_pivot import cuts, depth, rank, scan
from check_cut_quotient import reference
from check_cut_synth import add, gather, mul

ZERO, ONE = ('const', 0), ('const', 1)


def numeral(b, z):
    assert 0 <= z < 2**b
    if not b:
        return ZERO
    twice = mul(add(ONE, ONE), numeral(b-1, z//2))
    return add(twice, ONE) if z % 2 else twice


def strip(adj, s, t, q, b, stats):
    """Select original rows at each merge. Replay the final pivots for each source."""
    target = set(t)
    rows = {x: adj[x] & target for x in s}

    def keep(vs, h):
        if h:
            mid = len(vs)//2
            vs = keep(vs[:mid], h-1) + keep(vs[mid:], h-1)
        steps, _ = scan([rows[x] for x in vs], q, stats)
        return sorted(vs[i] for i, _, _ in steps)

    basis = keep(sorted(s), depth(len(s)))
    right = [rows[x] for x in basis]
    steps, _ = scan(right, q, stats)
    left = {}
    for x in s:
        c = [0]*len(basis)
        for _, j, norm in steps:
            err = int(j in rows[x])-sum(a for a, row in zip(c, right, strict=True) if j in row)
            c = [(a+err*u) % q for a, u in zip(c, norm, strict=True)]
        assert all(sum(a for a, row in zip(c, right, strict=True) if y in row) % q
                   == int(y in rows[x]) for y in t)
        left[x] = c
    r = rank(list(rows.values()), t)
    assert len(basis) == rank(list(rows.values()), t, q) <= r
    stats.update(cuts=1, drops=len(basis) < r, empty=not basis,
                 nonbinary=sum(z > 1 for c in left.values() for z in c))
    return r, [({x: numeral(b, left[x][i]) for x in s},
                {y: numeral(b, int(y in row)) for y in t}) for i, row in enumerate(right)]


class Tape:
    """Each binary gate overwrites its first input. Save both old values on a multiply."""
    def __init__(self):
        self.ops = bytearray()
        self.dst = array('I')
        self.src = array('i')

    def put(self, op, j, a):
        self.ops.append(op)  # 0 literal, 1 addition, 2 multiplication
        self.dst.append(j)
        self.src.append(a)

    def emit(self, f, j):
        op, x, *ys = f
        if op == 'const':
            assert x in (-1, 0, 1)
            self.put(0, j, x)
        elif op == 'leaf':
            assert 0 <= x < j
            self.put(0, j, 1)
            self.put(2, j, x)
        else:
            assert op in ('add', 'mul')
            self.emit(x, j)
            self.emit(ys[0], j+1)
            self.put(1 if op == 'add' else 2, j, j+1)

    def run(self, inputs, q):
        s = len(inputs)
        z = [a % q for a in inputs] + [0]*(max(self.dst)+1-s)
        saved = array('I')
        for op, j, a in zip(self.ops, self.dst, self.src, strict=True):
            if not op:
                z[j] = a % q
            elif op == 1:
                z[j] = (z[j]+z[a]) % q
            else:
                saved.append(z[j])
                saved.append(z[a])
                z[j] = z[j]*z[a] % q
        g = [0]*len(z)
        g[s] = 1
        for op, j, a in zip(reversed(self.ops), reversed(self.dst), reversed(self.src), strict=True):
            old, g[j] = g[j], 0
            if op:
                u = saved.pop() if op == 2 else 1
                v = saved.pop() if op == 2 else 1
                g[j] = (g[j]+old*u) % q
                g[a] = (g[a]+old*v) % q
        assert not saved
        return z[s], g[:s]


def build(raw, order, p, q, stats, hybrid, b=None):
    """Only the fixed-width variant uses the rational test cap to choose its width."""
    n, d = len(raw), depth(len(raw))
    b = (q-1).bit_length() if b is None else b
    assert q <= 2**b
    adj = list(map(set, raw))
    assert all(x not in row for x, row in enumerate(adj)) and sorted(order) == list(range(n))
    inc = [set() for _ in raw]
    for x, row in enumerate(adj):
        for y in row:
            inc[y].add(x)
    unit = 6*b+1+(3*2**p-1)+3
    price = [(1+len(adj[x])+len(inc[x]))*unit for x in range(n)]
    assert sum(price) <= (n+2*sum(map(len, raw)))*unit
    r, factors = 1, {}
    for s, t in cuts(order, d):
        a, factors[s, t] = strip(adj, s, t, q, b, stats)
        r = max(r, a)
    width = (d+2)*r
    tape = Tape()
    if hybrid:
        volume = min(r**p, (n+1)*r)
        leaf = 4*(2*d*sum(price)*p*width + (n+1)*volume*(2*d+12)*(d+2)**p*(4*p+10))
    else:
        leaf = 4*d*sum(price)*p*width + (2*d*n+6*2**d-5)*(7+3*p)*width**p
    multiplier = 1
    for i in range(p):
        multiplier = (i+1)*multiplier + (i+4)

    def extend(s, t, zs, outside, inherited):
        # A through-s term contracts on the left. A through-t term
        # contracts on the right and also restricts to the child s x s.
        source, target = set(s), set(t)
        f = len(factors[s, t])
        local = inherited+2*f+1
        assert local <= width
        across, child = [], []
        for z, earlier in zip(zs, outside, strict=True):
            assert len(earlier) == inherited
            src, dst = [], []
            for u, v in factors[s, t]:
                first = {x: gather([mul(u[a], z[a]) for a in sorted(source & adj[x])]) for x in s}
                second = {y: gather([mul(v[a], z[a]) for a in sorted(target & inc[y])]) for y in s+t}
                src.append((first, v))
                dst.append((u, second))
            assert len(earlier)+len(src)+len(dst) == local-1
            across.append(earlier+src+dst)
            child.append(earlier+dst)
        # Carry the count separately, even when there are no roles.
        return across, child, inherited+f, local if hybrid else width

    def atom(s, t, cols, j, R):
        """Bind at increasing addresses above j, then use only those cells and the endpoints."""
        s, t = sorted(s), sorted(t)
        vs, m, start = s+t, len(cols), len(tape.ops)
        top = j+1+2*len(vs)*m*R

        def slot(side, k, i, a):
            return j+1+((side*len(vs)+k)*m+i)*R+a

        for side, shore in enumerate((s, t)):
            for k, x in enumerate(vs):
                for i, col in enumerate(cols):
                    for a in range(R):
                        expr = col[a][side][x] if a < len(col) and x in shore else ZERO
                        before = len(tape.ops)
                        tape.emit(expr, slot(side, k, i, a))
                        assert len(tape.ops)-before <= price[x]
        stock = len(tape.ops)-start
        price_sum = sum(price[x] for x in vs)
        assert stock <= 2*m*R*price_sum

        def pair(k, x, l, y):
            term = ONE
            for i in reversed(range(m)):
                dot = gather([mul(('leaf', slot(0, k, i, a)), ('leaf', slot(1, l, i, a)))
                              for a in range(R)])
                term = mul(term, dot)
            return mul(mul(('leaf', x), ('leaf', n+y)), term)

        # The test uses the initial arity, also on shortened collision leaves.
        limit = (len(vs)+1)*R
        if hybrid and R**p > limit:
            rows = [gather([pair(k, x, l, y) for l, y in enumerate(t, len(s))])
                    for k, x in enumerate(s)]
            tape.emit(gather(rows), top)
            exact = stock+3+len(s)*(2+len(t)*(7+m*(6*R+2)+1))
            stats.update(direct=1, pairs=len(s)*len(t))
        else:
            tape.emit(ZERO, top)
            for key in product(reversed(range(R)), repeat=m):
                for side, shore in enumerate((s, t)):
                    u = top+1+side
                    tape.emit(ZERO, u)
                    for k, x in reversed(list(enumerate(shore, side*len(s)))):
                        term = ONE
                        for i in reversed(range(m)):
                            term = mul(term, ('leaf', slot(side, k, i, key[i])))
                        tape.emit(mul(('leaf', side*n+x), term), u+1)
                        tape.put(1, u, u+1)
                tape.put(2, top+1, top+2)
                tape.put(1, top, top+1)
            exact = stock+3+R**m*(4+len(vs)*(5+3*m))
            stats.update(expanded=1, tuples=R**m, ties=hybrid and R**p == limit)
        tape.put(0, j, 1)
        tape.put(2, j, top)
        size = len(tape.ops)-start
        assert size == exact
        if hybrid:
            assert size <= 4*(price_sum*p*R+(len(vs)+1)*min(R**p, limit)*(4*p+10))
        else:
            assert size <= 2*p*R*price_sum+3+R**p*(4+len(vs)*(5+3*p))
        stats.update(atoms=1, auxiliary=2*m*R*len(vs), stock=stock)

    def visit(vs, h, zs, outside, inherited, j):
        if not h:
            assert len(vs) <= 1
            tape.emit(ZERO, j)
            return
        mid = len(vs)//2
        s, t = vs[:mid], vs[mid:]
        a, left, kl, rl = extend(s, t, zs, outside, inherited)
        c, right, kr, rr = extend(t, s, zs, outside, inherited)
        visit(s, h-1, zs, left, kl, j)
        visit(t, h-1, zs, right, kr, j+1)
        tape.put(1, j, j+1)
        atom(s, t, a, j+1, rl)
        tape.put(1, j, j+1)
        atom(t, s, c, j+1, rr)
        tape.put(1, j, j+1)

    def sieve(rows, zs, j):
        if not rows:
            start = len(tape.ops)
            visit(order, d, zs, [[] for _ in zs], 0, j)
            assert len(tape.ops)-start <= leaf
            return
        head, *tail = rows
        sieve(tail, zs+[head], j)
        tape.emit(ZERO, j+1)
        for i in reversed(range(len(tail))):
            merged = [mul(a, b) for a, b in zip(head, tail[i], strict=True)]
            sieve(tail[:i]+[merged]+tail[i+1:], zs, j+2)
            tape.put(1, j+1, j+2)
        tape.put(0, j+2, -1)
        tape.put(2, j+1, j+2)
        tape.put(1, j, j+1)

    base = (p+2)*n
    sieve([[('leaf', (i+2)*n+x) for x in range(n)] for i in range(p)], [], base)
    assert min(tape.dst) >= base and max(tape.dst) < base+len(tape.ops)
    assert len(tape.ops) <= (leaf+1)*multiplier
    stats.update(programs=1, gates=len(tape.ops), rank_one=r == 1, arity_zero=p == 0,
                 repeated=any(len(adj[x]) < len(raw[x]) for x in order))
    return tape, r


def compare(raw, order, p, primes, rng, stats, hybrid):
    n = len(raw)
    raw = [row[:] for row in raw]
    for row in raw:
        if row:
            row.extend(rng.choices(row, k=2))
            rng.shuffle(row)
    cases = []
    for rows in ([[rng.randint(-2, 2) for _ in raw] for _ in range(p+2)],
                 [[1]*n, [(-1)**i for i in range(n)]]+[[1]*n]*p):
        cases.append((sum(rows, []), *reference(raw, rows, stats)))
    for q in primes:
        tape, _ = build(raw, order, p, q, stats, hybrid)
        for inputs, total, grad, pins in cases:
            value, adjoints = tape.run(inputs, q)
            assert value == total % q and adjoints == [g % q for g in grad]
            assert [a*g % q for a, g in zip(inputs, adjoints, strict=True)] == [v % q for v in pins]
            stats.update(sweeps=1, residues=len(pins), zeros=sum(
                not a and g != 0 for a, g in zip(inputs, adjoints, strict=True)))


def recover(raw, rows, rank_bound, drops, hybrid):
    """Generate a fresh program at each odd prime and update a single shifted column."""
    n, p, stats = len(raw), len(rows)-2, Counter()
    primes = (3, 5, 7, 11, 13, 17)
    b = max(primes).bit_length()
    inputs = sum(rows, [])
    total, grad, pins = reference(raw, rows, stats)
    radius, modulus, slots = (max(map(abs, inputs))*n)**(2+p), 1, [0]*len(pins)
    for q in primes:
        tape, r = build(raw, tuple(range(n)), p, q, stats, hybrid, b)
        assert r == rank_bound
        value, adjoints = tape.run(inputs, q)
        assert value == total % q and adjoints == [g % q for g in grad]
        inv = pow(modulus, -1, q)
        for i, g in enumerate(adjoints):
            slots[i] += modulus*((inputs[i]*g+radius-slots[i])*inv % q)
        modulus *= q
    assert modulus > 2*radius and [x-radius for x in slots] == pins
    assert stats['drops'] == drops and stats['negative'] > 0
    if hybrid and p == 3:
        assert stats['direct'] and stats['expanded'] and stats['ties']
    print("Joint recovery", dict(stats, n=n, p=p, modulus=modulus, radius=radius))


def gap(hybrid):
    n, p, q, stats = 42, 3, 17, Counter()
    raw = [list(range(x+1, n)) for x in range(n)]
    raw[2].append(0)
    cap = sum(map(len, raw))+n+1
    assert not accepts(list(map(set, raw)))
    assert guard(raw, cap, stats)[1] and guard([[x]+row for x, row in enumerate(raw)], cap, stats)[1]
    tape, r = build(raw, tuple(range(n)), p, q, stats, hybrid)
    assert r == 1
    expected = [0]*((p+2)*n)
    for x, y in product(range(n), repeat=2):
        if x == y:
            continue
        middle = [a for a in raw[x] if y in raw[a]]
        k = len(middle)
        expected[x] += perm(k, p)
        expected[n+y] += perm(k, p)
        for a in middle:
            for i in range(p):
                expected[(i+2)*n+a] += perm(k-1, p-1)
    total = sum(expected[:n])
    # New injections use 2 -> 0 as the first arc of one path, with y > 2.
    assert total == factorial(p)*(comb(n, p+2)+comb(n-3, p))
    value, pins = tape.run([1]*len(expected), q)
    assert value == total % q and pins == [x % q for x in expected]
    if hybrid:
        assert stats['direct'] and stats['expanded']
    print("Reverse arc", dict(stats, n=n, p=p, q=q, cap=cap, total=total, pins=len(pins)))


def suite(hybrid):
    print("Local width with pair fallback" if hybrid else "Fixed width with tuple expansion")
    rng, stats = Random(18297), Counter()
    for n in range(4):
        arcs = [(x, y) for x, y in product(range(n), repeat=2) if x != y]
        for mask in range(2**len(arcs)):
            raw = [[y for i, (z, y) in enumerate(arcs) if z == x and mask >> i & 1] for x in range(n)]
            compare(raw, tuple(range(n)), 1, (2, 3), rng, stats, hybrid)
    for n, p in ((0, 0), (1, 3), (5, 0), (5, 2), (6, 2), (7, 2)):
        raw = [[y for y in range(n) if x != y and rng.randrange(5) < 3] for x in range(n)]
        compare(raw, tuple(rng.sample(range(n), n)), p, (3, 17), rng, stats, hybrid)
    # A half-sum of the first three rows supplies the fourth in characteristic three.
    special = [[5, 6], [4, 6], [4, 5], [4, 5, 6]] + [[0, 1, 2, 3] for _ in range(4)]
    compare(special, tuple(range(8)), 2, (3,), rng, stats, hybrid)
    dense = [[y for y in range(5) if y != x] for x in range(5)]
    compare(dense, tuple(range(5)), 3, (5,), rng, stats, hybrid)
    dense[1] = [0, 3, 4]
    compare(dense, tuple(range(5)), 3, (3,), rng, stats, hybrid)
    assert all(stats[k] for k in ('repeated', 'nonbinary', 'negative', 'cancelled', 'zeros', 'arity_zero'))
    print("Tapes against permutations", dict(stats))
    # Both root rectangles have determinant -3.
    recover([[y for y in range(8) if x % 4 != y % 4] for x in range(8)],
            [[1, -2, 1, 0, 2, -1, 1, 2], [2, -1, -1, 1, 2, -1, 2, -2],
             [-2, 1, 2, 1, 1, 0, -1, 2], [1, -2, 2, 0, 1, -1, 2, 1]], 4, 2, hybrid)
    reverse = [list(range(x+1, 8)) for x in range(8)]
    reverse[2].append(0)
    recover(reverse, [[1, -1, 1, 1, -1, -1, 0, 1], [-1, 1, -1, 1, 0, 1, -1, 1],
                      [1, -1, 1, 0, 1, 1, 1, -1], [0, -1, 1, 1, 1, 1, 1, 1],
                      [1, 1, -1, 1, 1, 1, 0, 1]], 1, 0, hybrid)
    gap(hybrid)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    suite(False)
    suite(True)
