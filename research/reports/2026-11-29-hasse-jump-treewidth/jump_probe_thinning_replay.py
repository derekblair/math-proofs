"""Replay the existence proof for minimum terminal cut certificates.

Test both deletions against all feasible sides at each free owner.
The same independent family must certify every minimizer, and fail
on all strictly worse sides. This exponential check is independent
of the augmenting searches in jump_terminal_cut_replay.
"""
from collections import Counter
from itertools import combinations
from random import Random

from jump_probe_certificate_replay import dimension, valid, vertices
from jump_terminal_cut_replay import exterior_basis


def check(rows, left, right, stats):
    full = (1 << len(rows))-1
    allowed = full ^ right
    free = allowed ^ left
    ranks = {a: dimension(rows[i] & ~a for i in vertices(a))
             for a in range(full+1) if left & a == left and not a & right}
    minimum = min(ranks.values())
    vectors = {(v, b): rows[v] if b else 1 << v for v in vertices(allowed) for b in (0, 1)}
    pool = set(vectors)

    def enough(tags):
        return all(dimension(vectors[t] for t in tags if a >> t[0] & 1) >= a.bit_count()+minimum
                   for a in ranks)

    assert enough(pool)
    for v in vertices(free):
        can = [b for b in (0, 1) if enough(pool - {(v, b)})]
        assert can
        stats['forced' if len(can) == 1 else 'both possible'] += 1
        pool.remove((v, can[0]))
    basis = []
    for tag in sorted(pool):
        if dimension(vectors[p] for p in basis+[tag]) > len(basis):
            basis.append(tag)
    assert len(basis) == allowed.bit_count()+minimum
    for a, rank in ranks.items():
        candidate = a, exterior_basis(rows, a), exterior_basis(rows, full ^ a), basis
        assert valid(rows, left, right, candidate) == (rank == minimum)
        stats['minimizers' if rank == minimum else 'strictly worse'] += 1
    stats['terminal pairs'] += 1


def graph(n, edges):
    rows = [0]*n
    for i, j in edges:
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    return rows


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    stats = Counter()
    for n in range(5):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            rows = graph(n, (edges[i] for i in vertices(mask)))
            for a in range(1 << n):
                for b in range(1 << n):
                    if not a & b:
                        check(rows, a, b, stats)
            stats['graphs'] += 1
    assert stats['forced'] and stats['both possible'] and stats['strictly worse']
    print('all simple graphs through four vertices', dict(sorted(stats.items())))
    rng = Random(196802)
    stats = Counter()
    for n in range(5, 9):
        for _ in range(10):
            rows = graph(n, (e for e in combinations(range(n), 2) if rng.getrandbits(1)))
            for _ in range(64):
                a = rng.getrandbits(n)
                check(rows, a, rng.getrandbits(n) & ~a, stats)
            stats['graphs'] += 1
    print('seeded graphs through eight vertices', dict(sorted(stats.items())))
