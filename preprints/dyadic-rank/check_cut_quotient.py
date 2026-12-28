"""Bounded checks of the shared endpoint compiler. Run with python3 -B.

The oracle enumerates injections and computes unscaled partials without
division. The larger bipartite examples use closed counts at unit weights.
The counters describe model runs, excluding the cost of the Python oracle.
"""
from collections import Counter
from itertools import permutations
from math import perm, prod
from random import Random

from check_archive import c
from check_cut_dispatch import deliver
from check_cut_file import File, execute
from check_cut_odd import allowance, screen
from check_cut_records import Slice, dirty
from check_cut_synth import add, factor, gather, inject, mul, sample
from check_stored_jet import hosts


def classes(rows):
    """First vertex per support, with one member list at every address."""
    table, members, fixed = {}, [[] for _ in rows], []
    for x, row in enumerate(rows):
        i = table.setdefault(frozenset(row), x)
        members[i].append(x)
        if x == i:
            fixed.append(i)
    return fixed, members


def compile_quotient(raw, p, stats):
    assert p > 0
    n, e = len(raw), sum(map(len, raw))
    s = (2+p)*n
    adj = [dict.fromkeys(row) for row in raw]
    cols = [[] for _ in raw]
    for i, row in enumerate(adj):
        assert i not in row
        for a in row:
            cols[a].append(i)
    left, us = classes(adj)
    right, vs = classes(cols)
    ends = [[y for y in row if vs[y]] for row in adj]
    H = sum(sum(bool(us[x]) for x in src)*len(dst)
            for src, dst in zip(cols, ends, strict=True))
    W = sum(len(src)*len(row) for src, row in zip(cols, adj, strict=True))
    assert H <= W
    code = []

    def emit(f, j):
        op, u, *v = f
        if op == 'const':
            code.append((op, j, u, None))
        elif op == 'leaf':
            code.extend([('const', j, 1, None), ('mul', j, j, u)])
        else:
            emit(u, j)
            emit(v[0], j+1)
            code.append((op, j, j, j+1))

    for side, groups in enumerate((us, vs)):
        for i, group in enumerate(groups):
            emit(gather([('leaf', side*n+x) for x in group]), s+1+side*n+i)
    assert len(code) == 8*n

    def term(start, x, y, zs):
        # Materialize only the middle coordinates used by this bucket.
        rows = [[('leaf', (2+i)*n+z) for z in zs] for i in range(p)]
        xy = mul(('leaf', start+x), ('leaf', start+n+y))
        return mul(xy, inject(range(len(zs)), rows))

    main, diagonal = [], []
    visits = back = 0
    for x in left:
        buckets = {}
        for a in adj[x]:
            for y in ends[a]:
                buckets.setdefault(y, []).append(a)
                visits += 1
        for y, zs in buckets.items():
            main.append(term(s+1, x, y, zs))
            stats["same_label"] += x == y
    assert visits == H
    for i, row in enumerate(adj):
        zs = [a for a in row if i in adj[a]]
        diagonal.append(term(0, i, i, zs))
        back += len(zs)
    assert back <= e
    top = s+2*n+1
    emit(add(gather(main), mul(gather(diagonal), ('const', -1))), top)
    k = len(code)
    code.extend([('const', s, 1, None), ('mul', s, s, top)])
    assert all(s <= j <= s+k and (op == 'const' or
               (0 <= u <= s+k and 0 <= v <= s+k)) for op, j, u, v in code)
    assert len(code) <= 8*n+7+(H+len(main)+n+back)*(factor(p, 2)+7)
    assert len(code) <= 8*n+7+(2*H+n+e)*(factor(p, 2)+7)
    stats.update(programs=1, repeated=e > sum(map(len, adj)), walks=W, visits=H,
                 buckets=len(main), returns=back, gates=len(code), prelude=8*n,
                 reduced=H < W, identity=len(left) == len(right) == n > 0,
                 asymmetric=left != right)
    return code, k, W, H


def reverse(code, k, inputs):
    """Over the integers. Record both operands before overwriting a register."""
    s = len(inputs)
    z, stack = inputs+[0]*(k+1), []
    for op, j, u, v in code:
        if op == 'const':
            stack.append((j, ()))
            z[j] = u
        elif op == 'add':
            stack.append((j, ((u, 1), (v, 1))))
            z[j] = z[u]+z[v]
        else:
            assert op == 'mul'
            stack.append((j, ((u, z[v]), (v, z[u]))))
            z[j] = z[u]*z[v]
    g = [0]*len(z)
    g[s] = 1
    for j, edges in reversed(stack):
        old, g[j] = g[j], 0
        for u, weight in edges:
            g[u] += old*weight
    return z[s], g[:s]


def reference(raw, rows, stats):
    n = len(raw)
    total, grad, pins = 0, [0]*(len(rows)*n), [0]*(len(rows)*n)
    live = set()
    for images in permutations(range(n), len(rows)):
        x, y, *middle = images
        if all(a in raw[x] and y in raw[a] for a in middle):
            values = [row[i] for row, i in zip(rows, images, strict=True)]
            v = prod(values)
            total += v
            stats["injections"] += 1
            for j, i in enumerate(images):
                pos = j*n+i
                grad[pos] += prod(values[:j]+values[j+1:])
                pins[pos] += v
                if v:
                    live.add(pos)
    stats.update(oracles=1, pins=len(pins), negative=sum(x < 0 for x in pins),
                 cancelled=sum(pins[i] == 0 for i in live))
    return total, grad, pins


def packed(code, k, inputs, total, grad, pins, n, p, rng, stats):
    """One program across primes. Use dirty banks and shuffled signed queries."""
    s, radius = len(inputs), (2*n)**(p+2)
    qs, b, _ = screen((2*radius).bit_length())
    size, m = s+k+1, len(code)+1
    data = dirty(rng, size*b+17)
    frames = dirty(rng, m*(2+3*c(size)+2*b)+13)
    slots, modulus = [0]*s, 1
    for q in reversed(qs):
        file = File(data, 3, len(data).bit_length(), size, b)
        bank = Slice(frames, 5, len(frames).bit_length(), m, c(size), b)
        initial = [x % q for x in inputs]+[0]*(k+1)
        primal, adj = execute(bank, file, q, code, initial, s, stats)
        assert primal[s] == total % q and adj[:s] == [g % q for g in grad]
        inverse = pow(modulus, -1, q)
        for i in range(s):
            v = initial[i]*file.read(i) % q
            slots[i] += modulus*((v+radius-slots[i])*inverse % q)
        modulus *= q
    assert modulus > 2*radius and [x-radius for x in slots] == pins
    deliver(slots, pins, n, p, radius, b*len(qs)+1, 7, rng, stats)
    stats["hosts"] += 1


def bipartite(sizes):
    result = []
    for a, b in sizes:
        i = len(result)
        result.extend([list(range(i+a, i+a+b)) for _ in range(a)])
        result.extend([list(range(i, i+a)) for _ in range(b)])
    return result


def growth():
    stats, p = Counter(), 3
    for sizes in ([(3, 96)], [(1, 7), (3, 18), (4, 13), (1, 26)], [(3, 4)]*16):
        raw = bipartite(sizes)
        n = len(raw)
        code, k, W, H = compile_quotient(raw, p, stats)
        first, mid = [], []
        for a, b in sizes:
            for m, t in ((a, b), (b, a)):
                first += [(m-1)*perm(t, p)]*m
                mid += [t*(t-1)*perm(m-1, p-1)]*m
        assert reverse(code, k, [1]*(n*(p+2))) == (sum(first), first*2+mid*p)
        Q, C = allowance(n, sum(map(len, raw)), 2, p, 4)
        assert H == n and H <= Q and len(code) <= Q*C
        if len(sizes) == 1:
            assert Q < W and W == 3*96*99
        print("Bipartite n, walks, visits, quota at two, gates, total",
              (n, W, H, Q, len(code), sum(first)))


def main():
    rng, stats, banks = Random(18295), Counter(), Counter()
    special = [[], [[]], [[1, 2, 3], [4, 5], [4, 5], [4, 5], [], [1, 2, 3]],
               bipartite([(3, 4)]), [list(set(range(5))-{i}) for i in range(5)]]
    for index, raw in enumerate(special+list(hosts(rng))):
        n = len(raw)
        for row in raw:
            if row:
                row.extend(rng.choices(row, k=2))
                rng.shuffle(row)
        for p in ([3] if index < len(special) else [1, 2, 3]+([4] if n == 6 else [])):
            code, k, _, _ = compile_quotient(raw, p, stats)
            signed = [[rng.randint(-2, 2) for _ in raw] for _ in range(2+p)]
            alternate = [[1]*n, [(-1)**x for x in range(n)]]+[[1]*n]*p
            for rows in (signed, alternate):
                inputs = sum(rows, [])
                total, grad, pins = reference(raw, rows, stats)
                assert reverse(code, k, inputs) == (total, grad)
                assert [x*g for x, g in zip(inputs, grad, strict=True)] == pins
                stats['zero_nonzero_partial'] += sum(
                    not x and g != 0 for x, g in zip(inputs, grad, strict=True))
                for q in (2, 3, 17):
                    assert sample(code, k, q, inputs) == (total % q, tuple(g % q for g in grad))
                    stats['residue_tests'] += 1
                if index < len(special) and rows is signed:
                    packed(code, k, inputs, total, grad, pins, n, p, rng, banks)
    assert all(stats[key] for key in ("same_label", "negative", "cancelled", "identity",
                                      "reduced", "asymmetric", "repeated", "zero_nonzero_partial"))
    print("Quotient programs against permutations", dict(stats))
    print("Shared programs across packed runs", dict(banks))
    growth()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
