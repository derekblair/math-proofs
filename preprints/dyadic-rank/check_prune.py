"""Finite tests of degree/weight masks before two-step discovery."""
from collections import Counter
from itertools import permutations, product
from math import prod

from check_joint import check_output, literal
from check_rank_scale import scale
from check_template import checked_plan
from check_walk_tail import census


def masks(graph, rows):
    p = len(rows)-2
    _, _, _, deg = census(graph)
    left = {x for x, (_, d) in enumerate(deg) if d >= p and rows[0][x]}
    right = {x for x, (d, _) in enumerate(deg) if d >= p and rows[1][x]}
    mid = {x for x, (a, b) in enumerate(deg)
           if a and b and any(row[x] for row in rows[2:])}
    return left, mid, right


def envelope(n, flags):
    """The product uses unions and removes the diagonal on both sides."""
    X, U, Y = flags
    bound = 0
    for v in range(n):
        incoming = (X if v in U else set()) | (U if v in Y else set())
        outgoing = (U if v in X else set()) | (Y if v in U else set())
        bound += len(incoming-{v})*len(outgoing-{v})
    x, u, y = map(len, flags)
    assert bound <= len(U & X)*x*u+u*x*y+len(Y & X)*u*u+len(Y & U)*u*y
    if not (U & X or X & Y or Y & U):
        assert bound == u*x*y
    return bound


def scan(graph, flags):
    n = len(graph)
    h = n.bit_length()
    X, U, Y = flags
    out, fee = [], 0
    for x, row in enumerate(graph):
        out.append([])
        for y in row:
            fee += h+1  # vertex and continuation bit
            fee += 4*(1+h+1)+3+1  # mask reads, two ANDs, OR and branch
            if (x in X and y in U) or (x in U and y in Y):
                out[-1].append(y)
                fee += h+1
        fee += 1
    e, f = sum(map(len, graph)), sum(map(len, out))
    assert f <= e and fee == n + e*(h+4*(h+2)+5) + f*(h+1)
    return out, fee


def exhaustive():
    """All loopless inputs and triples of masks through order three."""
    stats = Counter()
    for n in range(4):
        arcs = list(permutations(range(n), 2))
        sets = [{x for x in range(n) if key >> x & 1} for key in range(2**n)]
        for flags in product(sets, repeat=3):
            cap = envelope(n, flags)
            peak = 0
            for key in range(2**len(arcs)):
                graph = [[] for _ in range(n)]
                for i, (x, y) in enumerate(arcs):
                    if key >> i & 1:
                        graph[x].append(y)
                kept, _ = scan(graph, flags)
                W, new = census(graph)[2], census(kept)[2]
                assert new <= min(W, cap)
                peak = max(peak, new)
                stats.update(comparisons=1, strict=new < W)
            # Last key has every off-diagonal arc.
            assert new == peak == cap
            stats.update(masks=1)
    return stats


def examples(n, p):
    full = [[x for x in reversed(range(n)) if x != v] for v in range(n)]
    sparse = [[x for x in row if v == 0 or x == 1] for v, row in enumerate(full)]
    asymmetric = [[x for x in row if (3*v+x) % 5] for v, row in enumerate(full)]
    noisy = [row+row[:1]+row[::3] for row in asymmetric]
    for graph in (full, sparse, noisy):
        dense = [[(1, -2, 3)[(x+i*i) % 3] for x in range(n)] for i in range(p+2)]
        disjoint = [[v if (x == i if i < 2 else x >= 2) else 0
                     for x, v in enumerate(row)] for i, row in enumerate(dense)]
        overlap = [[v if (2*x+i) % 3 else 0 for x, v in enumerate(row)]
                   for i, row in enumerate(dense)]
        for rows in (dense, disjoint, overlap):
            yield graph, rows


def verify(kept, rows, order, expected, stats):
    """Reuse the template sweeps. Reconstruct independently at four fixed primes."""
    n = len(kept)
    total, exact = expected
    plan = checked_plan(kept, len(rows)-2, stats)
    radius = (n*max([1]+[abs(v) for row in rows for v in row]))**len(rows)
    values = {key: 0 for key in product(range(len(rows)), order)}
    modulus = 1
    for q in (2, 17, 257, 65537):
        bits = q.bit_length()
        mem = plan.initialize(bits, stats)
        z, residues = plan.sweep(rows, q, bits, mem, stats)
        assert z == total % q and residues.keys() == values.keys()
        inverse = pow(modulus, -1, q)
        for key, r in residues.items():
            assert r == exact[key] % q
            values[key] += modulus*((r-values[key])*inverse % q)
        modulus *= q
    assert modulus > 2*radius
    for key, v in values.items():
        values[key] = v if v <= radius else v-modulus
        assert values[key] == exact[key]
    for i in range(len(rows)):
        assert sum(values[i, x] for x in order) == total
    check_output(values, radius, stats)
    stats.update(entries=len(values), row_sums=len(rows))


def signed():
    stats = Counter()
    for n, p in ((0, 3), (1, 3), (4, 3), (5, 3), (6, 3), (6, 4)):
        order = tuple(reversed(range(n)))
        for graph, rows in examples(n, p):
            s = masks(graph, rows)
            kept, fee = scan(graph, s)
            e, _, W, _ = census(graph)
            f, _, new, _ = census(kept)
            cap = envelope(n, s)
            assert new <= min(W, cap)
            allowance = 2*e+n*scale(1, p)
            stats.update(profiles=1, raw=e, kept=f, scan=fee, walks=W, remaining=new,
                         newly_within=new <= allowance < W,
                         certified_by_masks=cap <= allowance < W,
                         still_above=allowance < new)
            for assignment in permutations(order, p+2):
                x, y, *middle = assignment
                weight = prod(row[v] for row, v in zip(rows, assignment, strict=True))
                before = all(a in graph[x] and y in graph[a] for a in middle)
                after = all(a in kept[x] and y in kept[a] for a in middle)
                assert before*weight == after*weight
                stats.update(assignments=1, live=bool(before*weight))
            expected = literal(graph, order, rows)
            assert expected == literal(kept, order, rows)
            local = Counter()
            verify(kept, rows, order, expected, local)
            assert local['walks'] == new
            stats.update(entries=local['entries'], row_sums=local['row_sums'],
                         prime_sweeps=local['sweeps'])
    assert stats['certified_by_masks'] and stats['still_above'] and stats['live']
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('masks', dict(exhaustive()))
    print('profiles', dict(signed()))
