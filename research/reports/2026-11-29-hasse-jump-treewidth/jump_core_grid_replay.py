"""Balanced grid cuts, bounded palettes and completions of short traces.

Only grid vertices count toward balance. The binary cut matrix and all
profile and tape checks include the pendant path. Count both sides of
each cut. The trace test imposes no balance condition on completions.
"""

from collections import Counter
from itertools import combinations
from math import comb

from jump_assembly_replay import target
from jump_core_rank_replay import mask, rank
from jump_probe_certificate_replay import vertices
from jump_probe_table_replay import graph
from jump_profiles_replay import covers, directed_rows
from jump_two_replay import read


def instance(m, tail):
    """Use row-major names and attach the first new vertex to corner 0."""
    size = m*m
    n = size+tail
    edges = [(v, v+1) for v in range(size) if v % m != m-1]
    edges.extend((v, v+m) for v in range(size-m))
    edges.extend((0 if v == size else v-1, v) for v in range(size, n))
    lower = {v for v in range(size) if (v//m + v % m) % 2 == 0}
    lower.update(range(size+1, n, 2))
    arcs = frozenset((u, v) if u in lower else (v, u) for u, v in edges)
    assert len(arcs) == 2*m*(m-1)+tail
    assert all(x in lower and y not in lower for x, y in arcs)
    assert covers(n, arcs) == arcs
    rows = graph(n, arcs)
    assert len(set(rows)) == len(set(directed_rows(n, arcs))) == n
    assert max(row.bit_count() for row in rows) <= 4
    reached = 1
    for _ in range(n):
        for v in vertices(reached):
            reached |= rows[v]
    assert reached == (1 << n)-1
    return rows, arcs


def tape(m, tail, arcs):
    """Give each grid vertex its own colour. Retire old path ends."""
    size = m*m
    result = [(1, 0, 0)]
    for x in range(1, size):
        result.extend([(1, x, x), (2, 0, 0)])
    result.extend((4, x, y) for x, y in sorted(arcs) if max(x, y) < size)
    end, new, retired = size, size+1, size+2
    for v in range(size, size+tail):
        u, colour = (0, 0) if v == size else (v-1, end)
        join = (4, colour, new) if (u, v) in arcs else (4, new, colour)
        result.extend([(1, new, v), (2, 0, 0), join])
        if v > size:
            result.append((3, end, retired))
        result.append((3, new, end))
    assert len(result) == 2*size-1 + 2*m*(m-1) + 5*tail - int(tail > 0)
    return result


def minor(m, lines, rows, side, stats):
    """Choose one crossing per selected line and verify an identity submatrix."""
    size = m*m
    assert size <= 3*(side & ((1 << size)-1)).bit_count() <= 2*size
    horizontal, vertical = lines
    mixed = [i for i, a in enumerate(horizontal) if a & side and a & ~side]
    if 3*len(mixed) >= m:
        stats['row minors'] += 1
        step = 1
        starts = range(0, size, m)
    else:
        assert any(not a & side for a in horizontal)
        assert any(not a & ~side for a in horizontal)
        assert all(a & side and a & ~side for a in vertical)
        stats['column minors'] += 1
        step = m
        starts = range(m)
        mixed = list(range(m))
    chosen = max(([i for i in mixed if i % 2 == p] for p in (0, 1)), key=len)
    assert len(chosen) >= (m+5)//6
    assert all(i+1 < j for i, j in zip(chosen, chosen[1:]))
    crosses = []
    for i in chosen:
        for x in range(starts[i], starts[i]+(m-1)*step, step):
            y = x+step
            if (side >> x ^ side >> y) & 1:
                crosses.append((x, y) if side >> x & 1 else (y, x))
                break
    assert len(crosses) == len(chosen)
    right = mask(y for _, y in crosses)
    assert right.bit_count() == len(chosen) and not right & side
    assert all(side >> x & 1 and rows[x] & right == 1 << y for x, y in crosses)
    assert rank(rows, side) >= len(chosen)


def cuts(m, tail, exhaustive):
    rows, arcs = instance(m, tail)
    expression = tape(m, tail, arcs)
    for directed in (False, True):
        read(expression, len(rows), m*m+3, directed, target(arcs, directed))
    horizontal = [mask(range(i*m, (i+1)*m)) for i in range(m)]
    vertical = [mask(range(i, m*m, m)) for i in range(m)]
    lines = horizontal, vertical
    stats = Counter()
    if exhaustive:
        bases = (a for a in range(1 << (m*m)) if m*m <= 3*a.bit_count() <= 2*m*m)
        extras = range(1 << tail)
    else:
        bases = [sum(lineset[:m//2]) for lineset in lines]
        bases.extend(sum(lineset[::2]) for lineset in lines)
        extras = [0, (1 << tail)-1]
    for a in bases:
        for b in extras:
            minor(m, lines, rows, a | b << (m*m), stats)
    assert stats['row minors'] and stats['column minors']
    if exhaustive:
        expected = sum(comb(m*m, k) for k in range(m*m+1) if m*m <= 3*k <= 2*m*m)
        assert sum(stats.values()) == expected << tail
    print('exhaustive' if exhaustive else 'sample', m, tail, dict(stats),
          'two tape readings of length', len(expression))
    return stats


def traces(tail):
    """At j = ell + s count all extensions and check the explicit subfamily."""
    rows, _ = instance(3, tail)
    n = len(rows)
    full = (1 << n)-1
    ranks = [rank(rows, a) for a in range(full+1)]
    stats = Counter()
    for t in range(full+1):
        if t.bit_count() > 3:
            continue
        traces = [a for a in range(full+1) if a & t == a]
        for s in range(4):
            extras = [mask(xs) for xs in combinations(vertices(full ^ t), s)]
            assert len(set(extras)) == len(extras) == comb(n-t.bit_count(), s)
            for ell in range(t.bit_count(), 4):
                j = ell+s
                counts = Counter(a & t for a, r in enumerate(ranks) if r <= j)
                for w in traces:
                    assert all((w | b) & t == w and ranks[w | b] <= j for b in extras)
                    assert counts[w] >= len(extras) >= comb(n-ell, s)
                    stats['trace trials'] += 1
                    stats['constructed sides'] += len(extras)
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    total = Counter()
    for m in (3, 4):
        for tail in (0, 1, 2):
            total.update(cuts(m, tail, True))
    print('exhaustive total', dict(total))
    for m, tail in ((3, 128), (7, 31), (13, 8)):
        cuts(m, tail, False)
    print('short traces', dict(sum((traces(tail) for tail in (0, 1, 2)), Counter())))
