"""Build numbered cut programs and feed one into the recursive private caller.

Run with python3 -B. Compare values and every unscaled derivative against
integer enumeration. Count instructions separately from host-side setup.
"""
from collections import Counter
from random import Random

from check_cut_build import ONE, ZERO, independent_reference, strip
from check_cut_layers import Layers, coordinate, leaf, moments
from check_cut_link import compile_caller
from check_cut_padding import padded
from check_cut_pivot import depth
from check_cut_quotient import reference
from check_cut_synth import add, gather, mul
from check_rank_scale import fifth, scale
from check_tiled import coefficients


def length(f):
    if f[0] == 'const':
        return 1
    if f[0] == 'leaf':
        return 2
    return 1+length(f[1])+length(f[2])


def rate(p, b):
    a = (4*(10000*(b+1)+2))**5*4**14
    g = fifth(a)
    return 4*p+10+2*(g+(g**5 != a))


def build(raw, order, p, q, tensor, stats):
    n, b, h = len(raw), q.bit_length(), depth(len(raw))
    assert p >= 3 and sorted(order) == list(range(n))
    adj = list(map(set, raw))
    inc = [set() for _ in raw]
    for x, row in enumerate(adj):
        assert x not in row
        for y in row:
            inc[y].add(x)
    base = (p+2)*n
    tape = Layers(base, q, b, tensor, stats)
    tape.base = base+1
    r = 1
    U = 4*b+1+(2**p-1)+3
    price = [(1+len(adj[x])+len(inc[x]))*U for x in range(n)]
    J = rate(p, b)

    def scalar(f):
        return tape.table([f], 1, length(f))[0]

    def rectangle(s, t, cols):
        s, t = sorted(s), sorted(t)
        vs = s+t
        size, R = len(vs), len(cols[0])+1
        assert all(len(col)+1 == R for col in cols)
        # Emit even the unused half of each bank, and one extra zero column.
        bank = [col[a][side][x] if a < R-1 and x in shore else ZERO
                for side, shore in enumerate((s, t)) for x in vs
                for col in cols for a in range(R)]
        cost = sum(map(length, bank))
        assert cost <= 4*p*R*sum(price[x] for x in vs)
        ports = tape.table(bank, 2*size*p*R, cost)
        wires = [i*n+x for i in range(p+2) for x in vs]+ports
        start = len(tape.ops)

        def pair(x, y):
            value = ONE
            for i in reversed(range(p)):
                dot = gather([mul(leaf(wires[coordinate(0, x, i, a, size, p, R)]),
                                  leaf(wires[coordinate(1, y, i, a, size, p, R)]))
                              for a in range(R)])
                value = mul(value, dot)
            return mul(mul(leaf(vs[x]), leaf(n+vs[y])), value)

        if size < R**(p//2):
            out = scalar(gather([gather([pair(x, y) for y in range(len(s), size)])
                                 for x in range(len(s))]))
            stats['direct'] += 1
        else:
            out, = moments(tape, len(s), len(t), p, R, wires)
            stats['moments'] += 1
        assert len(tape.ops)-start <= 20*(size+1)*scale(R, p)*J
        return out

    def visit(vs, carry, d):
        nonlocal r
        if not d:
            assert len(vs) <= 1
            return scalar(ZERO)
        left, right = vs[:len(vs)//2], vs[len(vs)//2:]
        jobs = []
        for s, t in ((left, right), (right, left)):
            rank, factors = strip(adj, s, t, q, b, stats)
            r = max(r, rank)
            across, child = [], []
            for i, earlier in enumerate(carry):
                first, second = [], []
                for u, v in factors:
                    offset = (i+2)*n
                    a = {x: gather([mul(u[z], leaf(offset+z)) for z in sorted(adj[x] & set(s))])
                         for x in s}
                    c = {y: gather([mul(v[z], leaf(offset+z)) for z in sorted(inc[y] & set(t))])
                         for y in vs}
                    first.append((a, v))
                    second.append((u, c))
                across.append(earlier+first+second)
                child.append(earlier+second)
            assert len(across[0])+1 <= (h+2)*r
            jobs.append((s, t, across, child))
        results = [visit(s, child, d-1) for s, _, _, child in jobs]
        results.extend(rectangle(s, t, cols) for s, t, cols, _ in jobs)
        out = results[0]
        for j in results[1:]:
            out = scalar(add(leaf(out), leaf(j)))
        return out

    answer = visit(order, [[] for _ in range(p)], h)
    tape.put(0, base, 1)
    tape.put(2, base, answer)
    D = (h+2)*r
    tree = 2*h*p*D*sum(price)+(2*h*n+6*2**h-5)*scale(D, p)*J
    Q = sum(map(len, raw))*r+(n+1)*scale(r, p)
    H = 20*(4*h*p*(h+2)*U+(2*h+12)*(h+2)**p*J)+2
    assert max(tape.dst) < base+len(tape.ops)-1
    assert len(tape.ops) <= 20*tree+2 <= Q*H
    stats.update(programs=1, gates=2, rank_above_one=r > 1)
    return tape


def check():
    rng, tensor, stats = Random(182992), coefficients(), Counter()
    for n, p, q in ((0, 3, 3), (1, 4, 5), (3, 3, 5), (5, 4, 3), (6, 5, 17),
                    (8, 3, 3), (8, 3, 5), (5, 12, 3), (6, 16, 5)):
        if n == 8:
            raw = [[j for j in range(n) if i % 4 != j % 4] for i in range(n)]
            order = list(range(n))
        else:
            raw = [[j for j in range(n) if j != i and rng.randrange(4)] for i in range(n)]
            order = rng.sample(range(n), n)
        if n >= 3:
            raw[0] += raw[0][:2]
        src = build(raw, order, p, q, tensor, stats)
        for rows in ([[1]*n for _ in range(p+2)],
                     [[rng.randint(-1, 1) for _ in raw] for _ in range(p+2)]):
            total, grad = independent_reference(raw, rows)
            assert src.run(sum(rows, []), q) == (total % q, [g % q for g in grad])
            stats.update(partials=len(grad), sweeps=1, nonzero=bool(total % q))
    assert all(stats[k] for k in ('drops', 'direct', 'moments', 'nonzero', 'rank_above_one'))
    print('Directed interval programs', dict(stats), flush=True)

    n, p, q, stats = 5, 3, 3, Counter()
    raw = [[y for y in range(n) if x != y] for x in range(n)]
    raw[1].extend([0, 3])
    order = [4, 1, 0, 3, 2]
    rows = [[1, -1, 1, 0, 1], [-1, 1, -1, 1, 1], [1, 1, 0, 1, -1],
            [1, -1, -1, 1, 1], [-1, 1, 1, 1, 1]]
    ext, anchor = padded(raw, order, p, stats)
    src = build(ext, order+[n+x for x in order], p, q, tensor, stats)
    assert stats['gates'] == len(src.ops) and stats['direct'] and stats['moments']
    stats['independent'] = stats.pop('gates')
    print('Calling generated program', stats['independent'], flush=True)
    caller = compile_caller(ext, anchor, p, stats, src)
    total, grad, pins = reference(raw, rows, stats)
    inputs = sum(rows, [])
    value, adj = caller.run(inputs, q)
    assert value == total % q != 0 and adj == [g % q for g in grad]
    assert [(x*g) % q for x, g in zip(inputs, adj, strict=True)] == [z % q for z in pins]
    print('Doubled host with generated program', dict(stats, total=total, q=q, partials=len(adj)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
