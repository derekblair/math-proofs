"""Check local mass, syntax bounds and the effect of filtering. Run with python3 -B."""
from collections import Counter
from itertools import permutations, product
from math import comb, factorial
from random import Random

from check_archive import c
from check_keys import draw, plan
from check_prune import masks, scan
from check_shores import literal, paths, rank
from check_trace import degree


def measure(graph, order, k, stats):
    """Bound syntax with all single-role leaf tests failing or succeeding."""
    nodes = {}

    def visit(vs, d, index):
        if d == 0:
            assert len(vs) <= 1
            colors = {frozenset()}
            mass = [1]*(k+1)
            low = [1, 3]+[1]*(k-1)
            high = [1, 3+3*len(vs)]+[1]*(k-1)
        else:
            s, t = vs[:len(vs)//2], vs[len(vs)//2:]
            left = visit(s, d-1, 2*index)
            right = visit(t, d-1, 2*index+1)
            colors = {frozenset()}
            for here, there in ((s, t), (t, s)):
                colors.update(frozenset(graph[x]).intersection(there) for x in here)
            b = len(colors)
            mass, low, high = [1 << d], [1], [1]
            for a in range(1, k+1):
                uncut = left[0][a]+right[0][a]
                split = b**a*(left[0][a-1]+right[0][a-1]) if a > 1 else 0
                mass.append(max(uncut, split))
                for col, lengths in ((1, low), (2, high)):
                    size = 1
                    for j in range(a+1):
                        fan = b**a if 0 < j < a else 1
                        pair = left[col][j]+right[col][a-j]+2
                        size += comb(a, j)*(2+fan*pair)
                    lengths.append(size)
        assert low[0] == high[0] == 1 and mass[0] == 1 << d
        for a in range(1, k+1):
            assert mass[a] <= low[a] <= high[a] <= mass[a]*((1+6*2**a)*(d+1))**a
        stats.update(nodes=1, sandwiches=k, empty_exceptions=d > 0)
        nodes[index] = colors, mass, low, high
        return mass, low, high

    visit(order, c(len(order)), 1)
    return nodes


def compare(before, after, flags, order, stats):
    """Compare corresponding cuts, including padding on short paths."""
    _, mid, dst = flags
    assert before.keys() == after.keys()
    intervals = {1: order}
    for index in sorted(before):
        colors, mass, _, _ = before[index]
        new, reduced, _, _ = after[index]
        if 2*index in before:
            support = {row & target for row in colors for target in (mid, dst, mid | dst)}
            assert new <= support and len(new) <= 3*len(colors)-2
            stats.update(cuts=1, wider=len(new) > len(colors))
            vs = intervals.pop(index)
            intervals[2*index] = vs[:len(vs)//2]
            intervals[2*index+1] = vs[len(vs)//2:]
            # Restricting the combined alphabet to one shore zeroes
            # the rows supported on the other shore.
            for columns in (intervals[2*index], intervals[2*index+1]):
                r, b = rank(colors, columns), rank(new, columns)
                assert b <= 3*r
                stats.update(directed_ranks=1, tripled=0 < b == 3*r)
        for a, (m, r) in enumerate(zip(mass, reduced, strict=True)):
            assert r <= 3**degree(a)*m
            stats['mass_checks'] += 1
            stats['mass_grew'] += r > m


def small(stats):
    """Every loopless directed support through four vertices, with repeated arcs."""
    rng = Random(18284)
    for n in range(5):
        order = tuple(reversed(range(n)))
        arcs = list(permutations(order, 2))
        sets = [{x for x in order if key >> x & 1} for key in range(1 << n)]
        cache = {}
        for key in range(1 << len(arcs)):
            graph = [[] for _ in order]
            for j, (x, y) in enumerate(arcs):
                if key >> j & 1:
                    graph[x].extend([y]*(1+j % 2))
            before = measure(graph, order, 8, stats)
            stats['hosts'] += 1
            if n <= 3:
                cache[key] = before
                tree = plan(graph, order, Counter())[0]
                _, mass, low, high = before[1]
                for a in (2, 3):
                    code = draw(tree, n, a, Counter())[0]
                    assert mass[a] <= low[a] <= len(code) <= high[a]
                    stats.update(programs=1, instructions=len(code))
                triples = product(sets, repeat=3)
            else:
                triples = [tuple(rng.choices(sets, k=3))]
            for flags in triples:
                kept = scan(graph, flags)[0]
                if n <= 3:
                    # The filtered support has a submask of the current key.
                    subset = sum(1 << j for j, (x, y) in enumerate(arcs) if y in kept[x])
                    after = cache[subset]
                    stats['exhaustive_mask_pairs'] += 1
                else:
                    after = measure(kept, order, 8, stats)
                    stats['sampled_mask_pairs'] += 1
                compare(before, after, flags, order, stats)


def sharp(stats):
    """Each complete bipartite component contributes two rows, then six."""
    for p, q in product(range(3, 8), (1, 2, 3, 4, 8, 16, 32)):
        width = p+1
        half = q*width
        order = tuple(range(2*half))
        graph = []
        for x in order:
            start = ((x+half) % (2*half))//width*width
            graph.append(list(range(start, start+width)))
        # X, Z are the first and last positions of each part. Y is its interior.
        src = {x for x in order if x % width in (0, p)}
        dst = src.copy()
        mid = {x for x in order if x % width != 0}
        weights = [[int(x in sites) for x in order] for sites in (src, dst, *([mid]*p))]
        flags = masks(graph, weights)
        assert flags == (src, mid, dst)
        kept = scan(graph, flags)[0]
        before = measure(graph, order, p+2, stats)
        after = measure(kept, order, p+2, stats)
        compare(before, after, flags, order, stats)
        b, new = len(before[1][0]), len(after[1][0])
        assert b == 2*q+1 and new == 6*q+1 == 3*b-2
        for columns in (order[:half], order[half:]):
            assert rank(before[1][0], columns) == q
            assert rank(after[1][0], columns) == 3*q
        assert before[1][1][-1] == (1 << c(len(order)))*b**(p+2)
        assert after[1][1][-1] == (1 << c(len(order)))*new**(p+2)
        for host in (graph, kept):
            # Count allowed middle images independently for each distinct endpoint pair.
            total = 0
            for x, y in product(src, dst):
                if x != y:
                    choices = sum(y in host[z] for z in mid.intersection(host[x]))
                    total += comb(choices, p)*factorial(p)
            assert total == 4*q*factorial(p) > 0
        if q == 1 and p <= 4:
            args = order, paths(p), [set(order)]*(2+p), weights
            count, profile = literal(graph, *args)
            assert count == total and literal(kept, *args) == (count, profile)
            assert all(sum(profile[i:i+len(order)]) == total
                       for i in range(0, len(profile), len(order)))
            stats.update(literal_entries=len(profile), positive_entries=sum(x > 0 for x in profile))
        stats.update(sharp_families=1, injections=total)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    counts = Counter()
    small(counts)
    sharp(counts)
    print('mass and filtering', dict(counts))
