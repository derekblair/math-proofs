"""Section 16.1. Exchange at a smallest guard separating two terminal sets.

Enumerate both sides of every guard, including every assignment of separator
vertices to the sides. Minimize over all feasible pairs, allowing deletion
of terminals. Test the two exchanges at every minimum and every guard of a
region avoiding the terminals.
"""

from collections import Counter
from itertools import combinations

from jump_guide_search_replay import guards
from jump_width_holes_replay import adjacency


def all_guards(adj):
    names = range(sum(adj) + 1)
    return {(d, x) for d in names for x in names if guards(adj, d, x)}


def terminals(w, d, x):
    return w & d & ~x, w & ~d & ~x, w & x


def fits(a, b, c, d, x):
    return not (c & ~x or a & ~(d | x) or b & d & ~x)


def exchange(pairs, a, b, c, d, x, t, z):
    """Shrink the left side by T, keeping the right terminals outside it."""
    h = x & t & ~(c | z)
    pay = z & d & ~x
    new = (x & ~h) | pay
    assert (d & ~t, new) in pairs
    assert fits(a, b, c, d & ~t, new)
    assert new.bit_count() + h.bit_count() == x.bit_count() + pay.bit_count()
    return new.bit_count()


def check(full, pairs, a, b, c, stats):
    feasible = [(d, x) for d, x in pairs if fits(a, b, c, d, x)]
    best = min(x.bit_count() for _, x in feasible)
    extra = best - c.bit_count()
    assert 0 <= extra < min(a.bit_count(), b.bit_count())
    root = a | b | c
    stats['terminal triples'] += 1
    regions = [(t, z) for t, z in pairs if not t & (a | b)]
    for d, x in feasible:
        if x.bit_count() != best:
            continue
        stats['minimum pairs'] += 1
        if x & (a | b):
            stats['minimum pairs deleting terminals'] += 1
        # At the root the two closed sides are both strictly smaller.
        assert ((root & d) | x).bit_count() < root.bit_count()
        assert ((root & ~d) | x).bit_count() < root.bit_count()
        for t, z in regions:
            left = exchange(pairs, a, b, c, d, x, t, z)
            right = exchange(pairs, b, a, c, full ^ d, x, t, z)
            assert best <= min(left, right)
            h = (x & t & ~(c | z)).bit_count()
            l, r, u = (part.bit_count() for part in terminals(z, d, x))
            assert h <= min(l, r, extra) and u + h <= best
            # The two copies and the tie condition of Bounds.sizes.
            old = z.bit_count()
            assert max(l, r) + u + h <= old
            if max(l, r) + u + h == old:
                assert min(l, r) + u + h < root.bit_count()
            stats['guard comparisons'] += 1
            if h:
                stats[f'added {h}'] += 1


def labelled(sizes, stats):
    for n in sizes:
        full = (1 << n) - 1
        edges = list(combinations(range(n), 2))
        for code in range(1 << len(edges)):
            adj = adjacency(n, [e for i, e in enumerate(edges) if code >> i & 1])
            pairs = all_guards(adj)
            stats['graphs'] += 1
            # Identical triples give exactly the same feasible pairs.
            triples = set()
            for d, x in pairs:
                # At n=5 restrict to positive |X0 \\ W|. Offending then
                # forces one outsider, four terminals and no common part.
                if n == 5 and x.bit_count() != 1:
                    continue
                bags = (full ^ x,) if n == 5 else range(full + 1)
                for w in bags:
                    a, b, c = terminals(w, d, x)
                    if (x & ~w).bit_count() < min(a.bit_count(), b.bit_count()):
                        stats['offending witnesses'] += 1
                        triples.add((a, b, c))
            for a, b, c in triples:
                check(full, pairs, a, b, c, stats)


def controls():
    stats = Counter()
    # Two disjoint paths 0-3-5 and 1-4-6 with an extra terminal on each side.
    # Deleting both centres is minimum. Each exchange pays for both names.
    adj = adjacency(8, [(0, 3), (3, 5), (1, 4), (4, 6), (2, 0), (7, 6)])
    pairs = all_guards(adj)
    a, b, x = 0b111, 0b11100000, 0b11000
    assert (a, x) in pairs
    check(sum(adj), pairs, a, b, 0, stats)
    assert stats['added 2'] and stats['minimum pairs deleting terminals']
    print('two paths', dict(sorted(stats.items())))

    # On 0-1-...-7 the very same offending witness is no longer minimum.
    # Taking the two centres as T leaves one payment on either side.
    adj = adjacency(8, [(i, i+1) for i in range(7)])
    pairs = all_guards(adj)
    t, z = x, (1 << 2) | (1 << 5)
    assert (a, x) in pairs and (t, z) in pairs and not t & (a | b)
    assert (x & t & ~z).bit_count() == 2
    assert (z & a & ~x).bit_count() == (z & ~a & ~x).bit_count() == 1
    assert exchange(pairs, a, b, 0, a, x, t, z) == 1
    assert exchange(pairs, b, a, 0, sum(adj) ^ a, x, t, z) == 1
    stats = Counter()
    check(sum(adj), pairs, a, b, 0, stats)
    assert stats['added 1']
    print('one path, both inequalities fail before minimization', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    stats = Counter()
    labelled(range(5), stats)
    print('all labelled graphs through four vertices', dict(sorted(stats.items())))
    stats = Counter()
    labelled([5], stats)
    assert stats['added 1']
    print('five vertices, positive outsider count', dict(sorted(stats.items())))
    controls()
