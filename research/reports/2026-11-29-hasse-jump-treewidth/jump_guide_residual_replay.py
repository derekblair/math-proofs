"""Section 16.2. Check the unit-arc residual search against every source shore.

Vertices are one-bit masks. The third field of an arc tracks its identity
through permutations and reversals. All exhaustive oracles run outside the
search and are excluded from the arc inspection and unwind counts.
"""

from collections import Counter
from itertools import product

from jump_guide_first_replay import colourings, cuts
from jump_guide_search_replay import all_subsets, separated
from jump_width_holes_replay import adjacency
from jump_width_profiles_replay import bits


SOURCE, SINK = 1, 2


def capacity(arcs, shore):
    return sum(1 for x, y, _ in arcs if x & shore and not y & shore)


def search(arcs, reached):
    """Extract the first crossing. Unwind with the pending end of the path."""
    if reached & SINK:
        return SINK, reached, arcs, 0, 0
    for i, (x, y, label) in enumerate(arcs):
        if reached & x and not reached & y:
            rest = arcs[:i] + arcs[i+1:]
            end, seen, tail, probes, unwinds = search(rest, reached | y)
            if end == y:
                end = x
                arc = (y, x, label)
            else:
                arc = (x, y, label)
            return end, seen, [arc] + tail, probes + i + 1, unwinds + 1
    return None, reached, arcs, len(arcs), 0


def residual(vertices, arcs, budget, stats):
    n, m = vertices.bit_count(), len(arcs)
    remaining = [(x, y, i) for i, (x, y) in enumerate(arcs)]
    initial = {SOURCE | part: capacity(remaining, SOURCE | part)
               for part in all_subsets(vertices & ~(SOURCE | SINK))}
    optimum = min(initial.values())
    stats['runs'] += 1
    stats['shores'] += len(initial)
    total = 0
    result = None
    for sent in range(budget+1):
        stats['searches'] += 1
        end, reached, updated, probes, unwinds = search(remaining, SOURCE)
        assert unwinds == reached.bit_count() - 1 <= n - 1
        assert probes <= (n - 1) * m
        stats['inspections'] += probes
        stats['unwinds'] += unwinds
        total += probes + unwinds
        assert sorted(i for _, _, i in updated) == list(range(m))
        if end is None:
            assert not reached & SINK and capacity(remaining, reached) == 0
            assert initial[reached] == sent == optimum
            result = reached
            break

        assert end == SOURCE and reached & SINK
        previous = {i: (x, y) for x, y, i in remaining}
        for x, y, i in updated:
            if previous[i] != (x, y):
                assert previous[i] == (y, x)
                stats['reversals'] += 1
                if arcs[i] == (x, y):
                    stats['cancellations'] += 1
        remaining = updated
        # Include the final augmentation even when the budget is exceeded.
        for shore, original in initial.items():
            assert original == sent + 1 + capacity(remaining, shore)
        stats['potential checks'] += len(initial)

    assert (result is None) == (optimum > budget)
    assert sent + 1 == min(optimum, budget) + 1
    assert total <= (budget + 1) * (n - 1) * (m + 1)
    stats['work'] += total
    stats['work bound'] += (budget + 1) * (n - 1) * (m + 1)
    stats['rejections' if result is None else 'minima'] += 1
    return result


def split(adj, region, marks, t, z, a, b, stats):
    """Compare the returned shore with every affordable extra deletion."""
    active = region & ~z
    budget = t - z.bit_count()
    vertices = SOURCE | SINK
    arcs = []

    def inp(v):
        return v << 2

    def out(v):
        return v << (len(adj)+2)

    for v in bits(active):
        vertices |= inp(v) | out(v)
        arcs.extend([(inp(v), out(v))] * (t+1 if v & marks else 1))
        if v & a:
            arcs.extend([(SOURCE, inp(v))] * (t+1))
        if v & b:
            arcs.extend([(out(v), SINK)] * (t+1))
        for w in bits(adj[v] & active):
            arcs.extend([(out(v), inp(w))] * (t+1))

    answer = residual(vertices, arcs, budget, stats)
    affordable = [x for x in cuts(region & ~marks, budget)
                  if separated(adj, active & ~x, a, b)]
    if answer is None:
        assert not affordable
        return
    inputs = sum(v for v in bits(active) if answer & inp(v))
    outputs = sum(v for v in bits(active) if answer & out(v))
    assert not a & ~inputs and not b & outputs
    assert all(not adj[v] & active & ~inputs for v in bits(outputs))
    extra = inputs & ~outputs
    assert extra in affordable
    assert extra.bit_count() == min(x.bit_count() for x in affordable)
    stats[f'extra size {extra.bit_count()}'] += 1


def main():
    # The first path uses 4 -> 8. Reaching value two requires 8 -> 4.
    stats = Counter()
    trap = [(SOURCE, 4), (4, 8), (8, SINK), (SOURCE, 8), (4, SINK)]
    assert residual(15, trap, 2, stats) == SOURCE
    assert stats['cancellations'] == 1
    print('cancellation control', dict(sorted(stats.items())))

    stats = Counter()
    for n in range(2, 5):
        vertices = (1 << n) - 1
        pairs = list(product(bits(vertices), repeat=2))
        for length in range(5):
            for arcs in product(pairs, repeat=length):
                stats['lists'] += 1
                for budget in range(3):
                    residual(vertices, arcs, budget, stats)
    print('ordered directed multigraphs', dict(sorted(stats.items())))

    stats = Counter()
    # Two centres in the host graph. With only one present all valid queries
    # of positive remaining budget can separate the two sides. Include loops
    # to exercise graph arcs opposite to the split arcs.
    adj = adjacency(7, product(range(5), (5, 6)))
    for v in adj:
        adj[v] |= v
    for z, a, b in colourings(31):
        if z.bit_count() <= 1 and max(a.bit_count(), b.bit_count()) <= 3:
            split(adj, 63, 31, 1, z, a, b, stats)
    split(adj, 31, 31, 1, 0, 3, 28, stats)
    split(adj, 127, 31, 1, 0, 3, 28, stats)
    assert stats['extra size 0'] and stats['extra size 1'] and stats['rejections']
    print('split networks', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
