"""Compare exact palettes with the probe guide, another guide, both and all masks.

The second tape uses the earlier Python analogue of Two.discover 4 0.
The two explicit matching examples also allow an arbitrary second order.
"""

from collections import Counter
from itertools import combinations, permutations

from jump_exterior_span_replay import intervals, optimum, reading
from jump_probe_machine_replay import graph, machine
from jump_two_replay import assemble, covers, groups, induced, inflate, orders, quotient, read, rename, sweep


def compare(n, arcs, directed, first, second):
    a, b = intervals(first), intervals(second)
    full = {frozenset(s) for i in range(n+1) for s in combinations(range(n), i)}
    x, y, union, exact = (optimum(n, reading(arcs, directed), g) for g in (a, b, a | b, full))
    assert exact <= union <= min(x, y)
    return x, y, union, exact


def check(walk, n, rel, stats):
    arcs = covers(n, rel)
    first, _ = walk(tuple(graph(n, arcs)))
    blocks = [(xs, quotient(len(xs), induced(xs, rel), Counter())) for xs in groups(n, arcs)]
    passed = all(len(q[1]) <= 4 for _, q in blocks)
    for d in (False, True):
        if passed:
            k, tape = assemble(blocks, d)
        else:
            labels, roots, _, edges = quotient(n, rel, Counter())
            band, local, _ = sweep(len(roots), edges)
            k, tape = band + 2, inflate(labels, local)
        read(tape, n, k, d, reading(arcs, d))
        second = [v for op, _, v in tape if op == 1]
        x, y, both, exact = compare(n, arcs, d, first, second)
        assert y <= k and min(3, k) == min(3, exact)
        if d and arcs == {(0, 2), (2, 4), (4, 3), (3, 1)}:
            assert first == second == list(range(5))
            assert (x, y, both, exact) == (4, 4, 4, 3)
            stats['directed chain obstruction'] += 1
        if passed or exact <= 2:
            assert both == exact
        stats['readings'] += 1
        stats['sweeps'] += not passed
        stats['minimum at most two'] += exact <= 2
        stats['better than probe'] += both < x
        stats['better than second'] += both < y
        stats['better than both'] += both < min(x, y)
        stats['exact'] += both == exact
        stats['largest excess'] = max(stats['largest excess'], both-exact)
        stats['directed misses' if d else 'undirected misses'] += both > exact
    stats['orders'] += 1


def examples(walk):
    for n, arcs, other, expected in (
        (4, {(0, 2), (1, 3)}, [0, 2, 1, 3], (3, 2, 2, 2)),
        (5, {(0, 1), (2, 4)}, [0, 2, 4, 1, 3], (3, 3, 2, 2)),
    ):
        first, _ = walk(tuple(graph(n, arcs)))
        assert first == list(range(n))
        for d in (False, True):
            assert compare(n, arcs, d, first, other) == expected
        print('two readings', sorted(arcs), first, other, expected)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    walk = machine(Counter())
    small = Counter()
    for n in range(5):
        for rel in {rename(r, p) for r in orders(n) for p in permutations(range(n))}:
            check(walk, n, rel, small)
    assert small['orders'] == 243 and small['better than probe']
    print('all labelled orders through four vertices', dict(sorted(small.items())))
    extra = Counter()
    for path in permutations(range(5)):
        check(walk, len(path), frozenset(combinations(path, 2)), extra)
    assert extra['sweeps'] == 240
    print('all labelled five-vertex chains', dict(sorted(extra.items())))
    assert extra['directed chain obstruction'] == 1
    examples(walk)
    # The 120 total orders above are exactly the five-name relations
    # with all ten unordered pairs comparable.
    others = Counter()
    for rel in {rename(r, p) for r in orders(5) if len(r) < 10 for p in permutations(range(5))}:
        check(walk, 5, rel, others)
    assert small['orders'] + extra['orders'] + others['orders'] == 4474
    print('remaining labelled five-vertex orders', dict(sorted(others.items())))
    total = small + extra + others
    total['largest excess'] = max(m['largest excess'] for m in (small, extra, others))
    assert total['readings'] == 8948
    print('all orders through five', dict(sorted(total.items())))
