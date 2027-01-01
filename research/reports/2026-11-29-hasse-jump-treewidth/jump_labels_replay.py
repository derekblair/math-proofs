"""Transport the four kinds of interval-star labels through arbitrary item orders."""

from collections import Counter
from itertools import combinations_with_replacement, permutations, product

from jump_anchor_replay import expand, numbered
from jump_modulator_replay import optima


def oracle(k, p, shift, items):
    """Use optional destinations and integer padding as in PR #194."""
    anchors = [('anchor', i) for i in range(k)]
    roots = {e: ('root', e) for e in items}
    arcs = set(zip(anchors, anchors[1:]))
    fibres = {}
    for e, (s, t, d) in items.items():
        arcs.add((anchors[s], roots[e]))
        if t is not None:
            assert s < t < k
            arcs.add((roots[e], anchors[t]))
        fibres[roots[e]] = [('pred', e, j) for j in range(max(0, d-1))]

    beta = [sum(d for _, t, d in items.values() if t is not None and t <= i)
            for i in range(k)]
    pads = [p-shift-1-b if i == 0 else p-1-(b-beta[i-1]) for i, b in enumerate(beta)]
    for i, pad in enumerate(pads):
        fibres[anchors[i]] = [('dummy', i, j) for j in range(max(0, pad))]
    arcs.update((x, owner) for owner, leaves in fibres.items() for x in leaves)
    labels = anchors + list(roots.values()) + [x for leaves in fibres.values() for x in leaves]
    closure = arcs | {(x, x) for x in labels}
    for x in labels:
        closure.update(product([a for a, b in closure if b == x],
                               [b for a, b in closure if a == x]))
    return labels, fibres, arcs, closure, pads


def bijections(fibres, order, k, owners):
    """Choose the direction of each nontrivial leaf fibre independently."""
    base = [('anchor', i) for i in range(k)] + [('root', e) for e in order]
    number = {x: i for i, x in enumerate(base)}
    blocks = [[len(base)+j for j, v in enumerate(owners) if v == i] for i in range(len(base))]
    choices = [(b, b[::-1]) if len(b) > 1 else (b,) for b in blocks]
    for selected in product(*choices):
        result = number.copy()
        for x, indices in zip(base, selected):
            result.update(zip(fibres[x], indices, strict=True))
        yield result


def words(rest, arcs):
    """Generate the numbered extensions by recursively removing minimal vertices."""
    if not rest:
        yield ()
    for x in rest:
        if not any(a in rest and b == x for a, b in arcs):
            for tail in words(rest - {x}, arcs):
                yield (x,) + tail


def check(k, p, shift, triples, stats):
    items = dict(zip(('elm', 'ash', 'oak')[:len(triples)], triples, strict=True))
    labels, fibres, generator, closure, pads = oracle(k, p, shift, items)
    n = len(labels)
    stats['inputs'] += 1
    stats['empty'] += n == 0
    stats['repeated triples'] += len(set(triples)) < len(triples)
    stats['negative pad'] += any(b < 0 for b in pads)
    stats['zero size'] += any(d == 0 for _, _, d in triples)
    if n <= 6:
        expected = set()
        for positions in permutations(range(n)):
            f = dict(zip(labels, positions))
            if all(f[x] <= f[y] for x, y in closure):
                expected.add(tuple(sorted(labels, key=f.get)))
        assert expected
    for order in permutations(items):
        rows = [(s, k if t is None else t, d) for s, t, d in map(items.get, order)]
        windows, owners = expand(k, p, shift, rows)
        arcs, reach = numbered(k, windows, owners)
        assert n == k + len(order) + len(owners)
        assert all(i != j for i, j in reach)
        weak = reach | {(i, i) for i in range(n)}
        stats['item enumerations'] += 1
        if n <= 6:
            actual = set(words(set(range(n)), arcs))
            covers = {(i, j) for i, j in reach
                      if not any((i, z) in reach and (z, j) in reach for z in range(n))}
            pairs = {(2*i, 2*i+1) for i in range(n)}
            lifted = pairs | {(2*i, 2*j+1) for i, j in covers}
            assert optima(2*n, lifted)[:2] == (max(0, n-1), len(expected))
            stats['lift counts'] += 1
        for f in bijections(fibres, order, k, owners):
            assert set(f) == set(labels) and set(f.values()) == set(range(n))
            assert {(f[x], f[y]) for x, y in generator} == arcs
            assert {(f[x], f[y]) for x, y in closure} == weak
            stats['bijections'] += 1
            if n <= 6:
                assert {tuple(map(f.get, w)) for w in expected} == actual
                stats['extension set comparisons'] += 1


def main():
    stats = Counter()
    for k in range(3):
        choices = [(s, t, d) for s in range(k) for t in [*range(s+1, k), None]
                   for d in (0, 1, 3)]
        for m in range(4):
            for triples in combinations_with_replacement(choices, m):
                for p, shift in ((0, 1), (2, 0), (4, 1)):
                    check(k, p, shift, triples, stats)
    check(4, 13, 2, ((0, 3, 3), (0, 3, 3), (2, None, 4)), stats)
    assert all(stats.values())
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
