"""Finite tests for value/adjoint comparison, short tapes and the fit branch.

Run with python3 -B. The exhaustive cases use tiny alphabets. Larger hosts
exercise the discovered compiler only. No measurements here are bit times.
"""
from collections import Counter
from functools import cache
from itertools import product
from random import Random

from check_cut_odd import allowance
from check_stored_jet import literal


def alphabet(s, k):
    cells = range(s+k+1)
    gates = [('const', i, None) for i in (0, 1, -1)]
    gates += list(product(('add', 'mul'), cells, cells))
    a = [(op, j, u, v) for j in cells for op, u, v in gates]
    assert len(a) == len(cells)*(3+2*len(cells)**2) == len(set(a))
    return a


def sample(code, k, q, x):
    """One forward pass and one pullback, with unscaled input adjoints."""
    s = len(x)
    z = list(x)+[0]*(k+1)
    frames = []
    for op, j, u, v in code:
        if op == 'const':
            z[j] = u % q
            frames.append((j, ()))
        elif op == 'add':
            frames.append((j, ((u, 1), (v, 1))))
            z[j] = (z[u]+z[v]) % q
        else:
            frames.append((j, ((u, z[v]), (v, z[u]))))
            z[j] = z[u]*z[v] % q
    g = [0]*len(z)
    g[s] = 1
    for j, terms in reversed(frames):
        old, g[j] = g[j], 0
        for u, w in terms:
            g[u] = (g[u]+old*w) % q
    return z[s], tuple(g[:s])


def dual(code, k, q, x, dx):
    z = list(zip(x, dx, strict=True))+[(0, 0)]*(k+1)
    for op, j, u, v in code:
        if op == 'const':
            z[j] = u % q, 0
        else:
            (a, b), (c, d) = z[u], z[v]
            if op == 'mul':
                z[j] = a*c % q, (a*d+b*c) % q
            else:
                z[j] = (a+c) % q, (b+d) % q
    return z[len(x)]


def census():
    stats = Counter()
    for s, q in ((0, 3), (1, 3), (2, 2)):
        points = list(product(range(q), repeat=s))
        fwd, rev = {}, {}
        for code in product(alphabet(s, 0), repeat=2):
            sig = tuple(sample(code, 0, q, x) for x in points)
            outputs = []
            for x, (y, g) in zip(points, sig, strict=True):
                for dx in points:
                    out = dual(code, 0, q, x, dx)
                    assert out == (y, sum(a*b for a, b in zip(g, dx, strict=True)) % q)
                    outputs.append(out)
            key = tuple(outputs)
            assert fwd.setdefault(key, sig) == sig and rev.setdefault(sig, key) == key
            stats.update(tapes=1, samples=len(sig), jets=len(key))
        stats['classes'] += len(fwd)
    # Two scalar functions coincide everywhere but disagree on their tangent.
    for q in (2, 3, 5, 7):
        power = [('mul', 1, 0, 0)]+[('mul', 1, 1, 0)]*(q-2)
        for x in range(q):
            assert sample(power, 0, q, (x,)) == (x, (0,))
            assert dual(power, 0, q, (x,), (1,)) != (x, 1)
        # Scaled pins alone also miss this derivative at zero.
        delta = [('const', 2, -1, None), ('mul', 1, 1, 2), ('add', 1, 0, 1)]
        for x in range(q):
            value, (g,) = sample(power+delta, 1, q, (x,))
            assert value == 0 and g == 1
        # x - x^q has nonzero scaled pins away from zero. Multiply by
        # 1-x^(q-1) to hide the derivative from every scaled pin.
        hide = [('const', 3, -1, None)]+[('mul', 3, 3, 0)]*(q-1)
        hide += [('const', 2, 1, None), ('add', 3, 2, 3), ('mul', 1, 1, 3)]
        for x in range(q):
            value, (g,) = sample(power+delta+hide, 2, q, (x,))
            assert value == x*g == 0 and g == int(x == 0)
            stats['hidden_derivatives'] += g != 0
    print("Complete two-instruction classes", dict(stats))


def search(s, q, fn, upper):
    table = [(x, fn(*x)) for x in product(range(q), repeat=s)]
    count = capacity = comparisons = 0

    def accepts(code, k):
        nonlocal comparisons
        for x, pair in table:
            comparisons += 1
            if sample(code, k, q, x) != pair:
                return False
        return True

    assert len(table) == q**s
    for k in range(upper+1):
        a = alphabet(s, k)
        capacity += len(a)**(k+2)
        for code in product(a, repeat=k+2):
            count += 1
            if accepts(code, k):
                assert comparisons+len(table) <= (count+1)*q**s
                assert count <= capacity
                for x, (v, g) in table:
                    for dx, _ in table:
                        assert dual(code, k, q, x, dx) == (
                            v, sum(i*j for i, j in zip(g, dx, strict=True)) % q)
                return k, code, count, comparisons
        assert count == capacity
    assert comparisons <= count*q**s
    return None, None, count, comparisons


def hits():
    # The second target needs at least three instructions. It forces the
    # search to exhaust the first round and increase the scratch size.
    for q in (2, 3):
        a = search(2, q, lambda x, y: (x*y % q, (y, x)), 0)
        assert a[0] == 0 and a == search(2, q, lambda x, y: (x*y % q, (y, x)), 2)
        fn = lambda x, y: ((x*y+1) % q, (y, x))
        miss = search(2, q, fn, 0)
        assert miss[:3] == (None, None, 63**2)
        hit = search(2, q, fn, 1)
        assert hit[0] == 1 and hit == search(2, q, fn, 2)
        print("Search q, first tests, exhausted tests, second tests", q, a[2], miss[2], hit[2])
        print("Compared and reserved rows including reference", hit[3]+q**2, (hit[2]+1)*q**2)


def add(a, b):
    return 'add', a, b


def mul(a, b):
    return 'mul', a, b


def gather(terms):
    v = ('const', 0)
    for x in reversed(terms):
        v = add(v, x)
    return v


def inject(images, rows):
    if not rows:
        return 'const', 1
    u, *rest = rows
    free = mul(gather([u[i] for i in images]), inject(images, rest))
    bad = []
    for j, row in enumerate(rest):
        merged = rest[:]
        merged[j] = [mul(x, y) for x, y in zip(u, row, strict=True)]
        bad.append(inject(images, merged))
    return add(free, mul(gather(bad), ('const', -1)))


@cache
def factor(p, d):
    if p == 0:
        return 1
    return d+2+factor(p-1, d)+(p-1)*(factor(p-1, 2*d+1)+1)+5


def compile_pairs(raw, p):
    n = len(raw)
    rows = [[('leaf', r*n+x) for x in range(n)] for r in range(2+p)]
    adj = [list(dict.fromkeys(r)) for r in raw]
    walks = sum(len(adj[z]) for xs in adj for z in xs)
    terms = []
    for x, xs in enumerate(adj):
        buckets = {}
        for z in xs:
            for y in adj[z]:
                if x != z and z != y:
                    buckets.setdefault(y, []).append(z)
        for y, zs in buckets.items():
            if x != y and len(zs) >= p:
                terms.append(mul(mul(rows[0][x], rows[1][y]), inject(zs, rows[2:])))
    code = []

    def emit(f, j):
        op, u, *v = f
        if op == 'const':
            code.append((op, j, u, None))
            return j
        if op == 'leaf':
            code.extend([('const', j, 1, None), ('mul', j, j, u)])
            return j
        peak = max(emit(u, j), emit(v[0], j+1))
        code.append((op, j, j, j+1))
        return peak

    s = (p+2)*n
    k = emit(gather(terms), s)-s
    assert k+1 <= len(code) <= 1+2*walks*(factor(p, 2)+7)
    return code, k, walks


def bypass():
    rng, stats = Random(941820), Counter()
    for p in range(31):
        for d in range(9):
            _, C = allowance(2**d, 0, 1, p, 1)
            assert 1+2*(factor(p, 2)+7) <= C
            stats['coefficient_checks'] += 1
    for n, p, rep in product(range(8), (1, 2, 3, 4), range(5)):
        raw = [[y for y in range(n) if x != y and rng.randrange(5) < rep] for x in range(n)]
        for r in raw:
            if r:
                r.append(r[0])
                rng.shuffle(r)
        code, k, walks = compile_pairs(raw, p)
        # The rank-scale model requires p >= 3.
        if p >= 3:
            Q, C = allowance(n, sum(map(len, raw)), max(1, n), p, 4)
            assert walks <= Q and len(code) <= Q*C
            stats['rank_bypass'] += 1
        rows = [[rng.randint(-2, 2) for _ in raw] for _ in range(2+p)]
        total, pins = literal(raw, rows, stats)
        x = tuple(w for row in rows for w in row)
        for q in (2, 3, 5, 11):
            y, g = sample(code, k, q, x)
            assert y == total % q and [i*j % q for i, j in zip(x, g, strict=True)] == [
                a % q for a in pins]
        stats.update(programs=1, instructions=len(code), walks=walks, evaluations=4)
    print("Discovered programs", dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    census()
    hits()
    bypass()
