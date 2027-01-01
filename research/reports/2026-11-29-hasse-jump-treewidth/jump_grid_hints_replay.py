"""Check the linear grid sweep and the two choices of trace orientation.

Use actual instructions on three numberings per grid. Enumerate the trace
classes independently on small bipartite diagrams. Counts distinguish
complementary sides, even when their traces on the marks agree.
"""

from collections import Counter
from itertools import accumulate, combinations, product
from math import comb, factorial
from random import Random

from jump_assembly_replay import target
from jump_band_replay import sweep
from jump_core_grid_replay import instance
from jump_core_rank_replay import mask, rank
from jump_grid_replay import read
from jump_local_supports_replay import supports
from jump_probe_certificate_replay import vertices
from jump_probe_table_replay import graph
from jump_profiles_replay import rename


def check_tape(m, tail, rng, stats):
    rows, arcs = instance(m, tail)
    size, n = m*m, len(rows)
    assert max(row.bit_count() for row in rows) == 4
    # Move from the free tip to the origin, then along successive rows.
    position = [tail+v if v < size else n-1-v for v in range(n)]
    order = list(range(n-1, size-1, -1)) + list(range(size))
    assert [position[v] for v in order] == list(range(n))
    band, tape, final = sweep(n, rename(arcs, position))
    assert band == m and len(tape) == 1 + 3*n + 2*m*(m-1) + tail
    assert set(final) == set(range(m+2))

    # Every fork adds one vertex. On the balanced grid prefixes the
    # crossing rank is exactly the side length, including mid-row cuts.
    prefix, balanced = 0, 0
    for (op, _, _), support in zip(tape, supports(tape), strict=True):
        if op != 2:
            continue
        prefix += 1
        assert support == frozenset(range(prefix))
        used = prefix-tail
        if size <= 3*used <= 2*size:
            assert rank(rows, mask(order[:prefix])) == m
            balanced += 1
    assert prefix == n and balanced == 2*size//3 - (size+2)//3 + 1
    stats['balanced prefixes'] += balanced
    stats['grids'] += 1

    for names in (range(n), range(n-1, -1, -1), rng.sample(range(n), n)):
        named = [(op, i, names[order[j]] if op == 1 else j) for op, i, j in tape]
        colours = [None]*n
        for v in range(n):
            colours[names[v]] = final[position[v]]
        for directed in (False, True):
            expected = target(rename(arcs, names), directed)
            assert read(named, n, m+2, directed) == (tuple(colours), expected)
            stats['readings'] += 1
            stats['instructions read'] += len(named)


def grids():
    stats = Counter()
    rng = Random(87196)
    for m in (3, 4, 5, 6, 12, 24):
        for tail in (0, 1, 2, m+1, 3*m+2):
            check_tape(m, tail, rng, stats)
    assert stats['readings'] == 180
    return stats


def check_traces(rows, stats):
    n = len(rows)
    full = (1 << n)-1
    ranks = [rank(rows, a) for a in range(full+1)]
    # For a support A, minimize its completion count at its own rank
    # among assignments on exactly ell names. Include ell = 0 and n.
    best = [[full+1]*(n+1) for _ in ranks]
    for t in range(full+1):
        ell = t.bit_count()
        free = vertices(full ^ t)
        extras = [[mask(xs) for xs in combinations(free, s)] for s in range(len(free)+1)]
        hist = {}
        for a, r in enumerate(ranks):
            hist.setdefault(t & a, [0]*(n+1))[r] += 1
        counts = {w: list(accumulate(h)) for w, h in hist.items()}
        assert len(counts) == 1 << ell
        for w, totals in counts.items():
            assert totals == counts[t ^ w]
            assert totals[-1] == 1 << len(free)
            stats['traces'] += 1
            small = min(w, t ^ w, key=int.bit_count)
            flip = full if small != w else 0
            stats['complement traces'] += bool(flip)
            for s, layer in enumerate(extras):
                j = small.bit_count()+s
                witness = {(small | u) ^ flip for u in layer}
                assert all(t & a == w and ranks[a] <= j for a in witness)
                assert len(witness) == comb(n-ell, s) <= totals[j]
                stats['constructed sides'] += len(witness)
                stats['layers'] += 1
        for a, r in enumerate(ranks):
            best[a][ell] = min(best[a][ell], counts[t & a][r])

    for a, r in enumerate(ranks):
        minimum = best[a]
        assert minimum == list(accumulate(minimum, min)) and minimum[-1] == 1
        for ell, count in enumerate(minimum):
            for s in range(n-ell+1):
                j = ell//2+s
                if j <= r:
                    assert count >= comb(n-ell, s)
                    stats['hardness bounds'] += 1
                elif j == r+1 and ell >= 2 and s and count < comb(n-ell, s):
                    # Lowering the rank hypothesis by one can fail even
                    # on a nonzero rank and a nonempty added layer.
                    stats['one-rank failures'] += 1
    stats['graphs'] += 1


def tight_case():
    # An edge beside a three-vertex path. Prescribing opposite bits on
    # the edge consumes the rank budget, leaving the entire path on one
    # side or the other. With ell=2 and s=1 the required rank would be 2.
    rows = graph(5, [(0, 2), (1, 3), (1, 4)])
    side = mask([0])
    assert rank(rows, side) == 1
    feasible = [a for a in range(32) if rank(rows, a) <= 1]
    hits = {t: {a for a in feasible if a & t == side & t}
            for t in range(32) if t.bit_count() <= 2}
    assert hits[mask([0, 2])] == {side, mask([0, 1, 3, 4])}
    assert min(map(len, hits.values())) == 2 < comb(5-2, 1)


def traces():
    stats = Counter()
    for n in range(7):
        # All height-at-most-two diagrams with this fixed bipartition.
        edges = list(product(range(n//2), range(n//2, n)))
        for code in range(1 << len(edges)):
            check_traces(graph(n, (edges[i] for i in vertices(code))), stats)
    assert stats['graphs'] == 600 and stats['one-rank failures'] > 0
    print('bipartite', dict(sorted(stats.items())))
    grids = Counter()
    for tail in (0, 1):
        check_traces(instance(3, tail)[0], grids)
    print('grid traces', dict(sorted(grids.items())))


def cutoffs():
    # Test the polynomial comparison directly at and above its sufficient
    # cutoff, using sample coefficients of several bit lengths.
    trials = 0
    for c, e, ell in product((0, 1, 2, 31, 2**64, 2**676), range(10), range(12)):
        cutoff = 2*(ell+e+1) + factorial(e+1)*c*2**e
        for n in (cutoff, cutoff+1, 3*cutoff):
            assert c*(n+1)**e < comb(n-ell, e+1)
            trials += 1
    return trials


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    print('sweeps', dict(sorted(grids().items())))
    traces()
    tight_case()
    print('strict cutoff comparisons', cutoffs())
