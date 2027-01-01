"""Intersect cut bounds on component quotients with the two-colour guard."""

from collections import Counter
from itertools import permutations
from random import Random

from jump_assembly_replay import groups, least, target
from jump_cut_palette_replay import partition
from jump_cut_table_replay import bank
from jump_profiles_replay import covers, orders, quotient, rename
from jump_two_replay import allowed, assemble, induced


def check(n, order, stats, known=None, modes=(False, True)):
    edges = covers(n, order)
    parts = [(g, quotient(len(g), induced(g, order), Counter())) for g in groups(n, edges)]
    peak = max((len(q[1]) for _, q in parts), default=0)
    _, _, _, reduced = quotient(n, order, Counter())
    sweep = 2+max((abs(x-y) for x, y in reduced), default=0)
    assert len(bank(peak)) == 3**peak
    stats['largest order'] = max(stats['largest order'], n)
    stats['largest quotient'] = max(stats['largest quotient'], peak)
    for d in modes:
        k = known if known is not None else least(n, d, target(edges, d))[0]
        left, right = 1, 1
        for _, (_, roots, _, graph) in parts:
            _, a, _, b, _, _ = partition(len(roots), target(graph, d))
            left, right = max(left, a), max(right, b)
        assert 1 <= left <= k <= right <= 2*left
        easy = allowed(n, peak, 4, 0)
        cap = assemble(parts, d)[0] if easy else sweep
        lo, hi = max(left, min(3, cap)), min(right, cap)
        assert lo <= k <= hi <= 2*lo
        assert min(3, lo) == min(3, hi) == min(3, k)
        stats['readings'] += 1
        stats['literal minima'] += known is None
        stats['guard'] += easy
        stats['sweep'] += not easy
        stats['raised lower'] += lo > left
        stats['lowered upper'] += hi < right
        stats['cut beats sweep'] += hi < cap
        stats['singleton'] += lo == hi
        stats['open'] += lo < hi


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    counts = Counter()
    for n in range(5):
        for order in {rename(r, p) for r in orders(n) for p in permutations(range(n))}:
            check(n, order, counts)
    rng = Random(77196)
    # The induced four-vertex path excludes two colours. The ordinary
    # chain construction uses three. Duplicating a layer preserves both.
    for r in range(4, 10):
        for copies, size in ((1, 1), (2, 3), (5, 2)):
            n = copies*r*size
            order = frozenset((i, j) for i in range(n) for j in range(i+1, n)
                              if i//(r*size) == j//(r*size) and i//size < j//size)
            check(n, order, counts, 3)
            perm = list(range(n))
            rng.shuffle(perm)
            check(n, rename(order, perm), counts, 3)
    for m in (5, 40, 128):
        check(2*m, frozenset((i, i+m) for i in range(m)), counts, 2)
    # The five-cycle needs three colours but the separated upper bound is four.
    pentagon = frozenset({(0, 1), (1, 2), (0, 2), (3, 2), (3, 4), (0, 4)})
    check(5, pentagon, counts, modes=(False,))
    assert counts["cut beats sweep"] and counts["open"] and counts["raised lower"]
    print('local cuts', dict(sorted(counts.items())))
