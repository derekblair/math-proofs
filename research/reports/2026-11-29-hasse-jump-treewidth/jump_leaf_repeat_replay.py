"""Compare repetition closure with direct enumeration of compressed chains.

The target is one fork with two tips. Along a chain, occurrences of each
name are an interval. Adjacent equal bags coalesce, so at most 2n changes
remain. The direct search tracks edge witnesses and never applies the
separator test. The row search has no chain length cutoff.
"""

from collections import Counter
from itertools import combinations, product

from jump_width_holes_replay import adjacency
from jump_width_profiles_replay import bits, subsets


def merge(adj, options, left, right):
    z = sum(adj)
    out = set()
    for bag, (a, x), (b, y) in product(options, left, right):
        if bag & x & ~a or bag & y & ~b or x & y & ~bag:
            continue
        if any(adj[v] & z & ~side for side in (x, y) for v in bits(side & ~bag)):
            continue
        out.add((bag, bag | x | y))
    return out


def closure(adj, options, left, right, stats):
    z = sum(adj)
    rows = merge(adj, options, {(a, a) for a in left}, {(b, b) for b in right})
    fixed = {b for b, seen in rows if seen == z}
    for j in range(3**len(adj)+1):
        fresh = merge(adj, options, rows, {(0, 0)}) - rows
        if not fresh:
            break
        rows |= fresh
        assert len(rows) <= 3**len(adj)
    else:
        raise AssertionError('row bound exceeded')
    stats['most growth rounds'] = max(stats['most growth rounds'], j)
    return fixed, {b for b, seen in rows if seen == z}


def enumerate_chains(z, edges, options, left, right, stats):
    witness = {b: sum(1 << i for i, e in enumerate(edges) if b & e == e)
               for b in set(options + left + right)}
    fixed, expanded = set(), set()

    def visit(top, seen, covered, changes):
        assert changes <= 2*z.bit_count()
        stats['chains'] += 1
        if seen == z and covered == (1 << len(edges))-1:
            expanded.add(top)
            if changes == 0:
                fixed.add(top)
        for b in options:
            # An absent name that has occurred below cannot reappear.
            if b != top and not b & seen & ~top:
                visit(b, seen | b, covered | witness[b], changes+1)

    for a, b, c in product(left, right, options):
        if not a & b & ~c:
            visit(c, a | b | c, witness[a] | witness[b] | witness[c], 0)
    return fixed, expanded


def main():
    stats = Counter()
    for n in range(4):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if code >> i & 1]
            adj = adjacency(n, edges)
            z = sum(adj)
            for boundary in sorted({0, 1 & z}):
                for width in range(max(1, n)):
                    # Vary the root capacity, mask and two terminal demands.
                    bags = list(subsets(z, 0))
                    choices = [tuple(b for b in bags if b & boundary == mask
                                     and (b & ~boundary).bit_count() <= load
                                     and b.bit_count() <= width+1)
                               for mask in subsets(boundary, 0)
                               for load in range(min(n, width+1)+1)]
                    for options, left, right in product(sorted(set(choices)), repeat=3):
                        fixed, expanded = closure(adj, options, left, right, stats)
                        expected = enumerate_chains(z, [1 << x | 1 << y for x, y in edges],
                                                    options, left, right, stats)
                        assert (fixed, expanded) == expected
                        stats['targets'] += 1
                        stats['strict row gains'] += int(fixed < expanded)
                        stats['strict decision gains'] += int(not fixed and bool(expanded))
                        stats['rejected'] += int(not expanded)
    assert stats['strict decision gains'] and stats['rejected'] and stats['most growth rounds'] >= 2
    print('repetitions through three', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
