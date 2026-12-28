"""Compare named postorder answers with guarded runs on anonymous leaves.

The named side enumerates permutations. The anonymous side uses the direct
closed-set predicate from the cuts replay at the root. It skips unsupported
requests except in the small raw-word controls.
"""

from collections import Counter
from itertools import permutations, product

from jump_annotation_cuts_replay import root, subsets


def named(t, palette, selected):
    """Interpret directed terms and answer 'flag' and 'paired' on named vertices."""
    match t:
        case ('empty',):
            return {}, set(), ()
        case ('leaf', x, i):
            return {x: i}, set(), (any(b == x for _, b in selected),
                                   any(a == x for a, _ in selected))
        case ('fork', left, right):
            a, d, u = named(left, palette, selected)
            b, e, v = named(right, palette, selected)
            assert a.keys().isdisjoint(b)
            bits = tuple(any(src.get(x) == i and dst.get(y) == j for x, y in selected)
                         for src, dst in ((a, b), (b, a))
                         for i, j in product(palette, repeat=2))
            return a | b, d | e, u + v + bits
        case (op, i, j, child):
            a, d, u = named(child, palette, selected)
            if op == 'paint':
                return {x: j if k == i else k for x, k in a.items()}, d, u
            assert op == 'link' and i != j
            d.update((x, y) for x, y in product(a, repeat=2) if a[x] == i and a[y] == j)
            return a, d, u


def feasible(vertices, arcs):
    possible = set()
    for order in permutations(vertices):
        if all(order.index(x) < order.index(y) for x, y in arcs):
            possible.update(subsets(arcs.intersection(zip(order, order[1:]))))
    return possible


def room(colours):
    ports = [(k, side) for k, inc, out in colours
             for side, used in enumerate((inc, out)) if used]
    return len(ports) == len(set(ports))


def requests(cells, endpoints, raw, stats):
    """One bit per distinct cell. A repeated palette entry repeats that bit."""
    if not raw:
        for chosen in subsets(endpoints):
            yield tuple(cell in chosen for cell in cells), chosen
        return
    for bits in product((False, True), repeat=len(cells)):
        stats['raw matrices'] += 1
        values = dict(zip(cells, bits))
        if any(values[c] != b for c, b in zip(cells, bits)):
            stats['inconsistent repeats'] += 1
            continue
        chosen = {c for c in values if values[c]}
        if not chosen <= endpoints.keys():
            stats['unsupported'] += 1
            continue
        yield bits, chosen


def runs(t, cells, raw, stats):
    """Bottom-up runs with explicit anonymous graphs, retaining all live slots."""
    match t:
        case ('empty',):
            yield (), (), set(), set()
        case ('leaf', _, i):
            for bits in product((False, True), repeat=2):
                yield bits, ((i, *bits),), set(), set()
        case ('fork', left, right):
            for l, r in product(runs(left, cells, raw, stats), runs(right, cells, raw, stats)):
                u, a, d, s = l
                v, b, e, h = r
                offset = len(a)
                c = a + b
                arcs = d | {(x + offset, y + offset) for x, y in e}
                old = s | {(x + offset, y + offset) for x, y in h}
                endpoints = {}
                for x, (i, _, out) in enumerate(c):
                    for y, (j, inc, _) in enumerate(c):
                        if out and inc and (x < offset) != (y < offset):
                            key = (int(x >= offset), i, j)
                            assert key not in endpoints and key in cells
                            endpoints[key] = (x, y)
                for bits, chosen in requests(cells, endpoints, raw, stats):
                    fresh = {endpoints[key] for key in chosen}
                    tails = {x for x, _ in fresh}
                    heads = {y for _, y in fresh}
                    after = tuple((k, inc and x not in heads, out and x not in tails)
                                  for x, (k, inc, out) in enumerate(c))
                    if room(after):
                        yield u + v + bits, after, arcs, old | fresh
                    else:
                        stats['fork capacity'] += 1
        case (op, i, j, child):
            for u, c, d, s in runs(child, cells, raw, stats):
                if op == 'paint':
                    after = tuple((j if k == i else k, inc, out) for k, inc, out in c)
                    if room(after):
                        yield u, after, d, s
                    else:
                        stats['paint capacity'] += 1
                else:
                    x = [a for a, v in enumerate(c) if v[0] == i]
                    y = [b for b, v in enumerate(c) if v[0] == j]
                    yield u, c, d | set(product(x, y)), s


def prefixes(word, size):
    for i in range(len(word) + 1):
        yield word[:i], size


def outgoing(t, width, start=0):
    """Locate the outgoing flags, skipping both matrices even for repeated labels."""
    match t:
        case ('empty',):
            return [], start
        case ('leaf', _, _):
            return [start + 1], start + 2
        case ('fork', left, right):
            a, mid = outgoing(left, width, start)
            b, end = outgoing(right, width, mid)
            return a + b, end + 2 * width**2
        case (_, _, _, child):
            return outgoing(child, width, start)


def check(t, palette, stats, raw=False):
    labels, arcs, blank = named(t, palette, set())
    # Dictionary insertion order gives the name of each anonymous leaf position.
    names = tuple(labels)
    expected = feasible(names, arcs)
    reference = Counter()
    for selected in expected:
        answer = named(t, palette, selected)[2]
        reference.update(prefixes(answer, len(selected)))
    actual = Counter()
    seen = set()
    flags, length = outgoing(t, len(palette))
    assert length == len(blank) and len(flags) == len(names)
    cells = tuple(product((0, 1), palette, palette))
    for word, colours, d, s in runs(t, cells, raw, stats):
        assert len(word) == len(blank) and tuple(k for k, _, _ in colours) == tuple(labels.values())
        assert {(names[x], names[y]) for x, y in d} == arcs
        if any(inc or out for _, inc, out in colours):
            stats['open root'] += 1
            continue
        if not root(len(names), d, s):
            stats['failed root'] += 1
            if any(len({e[i] for e in s}) < len(s) for i in (0, 1)):
                stats['shared slot'] += 1
            continue
        selected = frozenset((names[x], names[y]) for x, y in s)
        assert selected not in seen and selected in expected
        assert word == named(t, palette, selected)[2]
        seen.add(selected)
        size = sum(word[i] for i in flags)
        assert size == len(s)
        actual.update(prefixes(word, size))
    assert seen == expected and actual == reference
    assert len({p for p, _ in actual if len(p) == length}) == len(expected)
    stats['terms'] += 1
    stats['accepted'] += len(seen)
    stats['nonzero prefix-size entries'] += len(actual)
    return seen


def forward():
    stats = Counter()
    names = (29, 7, -1, 90)
    for n in range(1, 5):
        vertices = names[:n]
        palette = tuple(range(n))
        for arcs in subsets((i, j) for i in palette for j in palette if i < j):
            for reverse in (False, True):
                leaves = [('leaf', vertices[i], i) for i in palette]
                t = leaves[0]
                for u in leaves[1:]:
                    t = ('fork', u, t) if reverse else ('fork', t, u)
                for i, j in sorted(arcs):
                    t = ('link', i, j, t)
                check(t, palette[::-1] if reverse else palette, stats)
    assert stats['shared slot'] and stats['failed root']
    print('forward DAGs', dict(sorted(stats.items())))


def controls():
    raw = Counter()
    a, b, c, d = [('leaf', x, i) for x, i in zip('abcd', (0, 1, 2, 0))]
    empty = ('empty',)
    ab = ('fork', a, b)
    for t in (('fork', empty, empty), ('fork', a, empty), ('fork', empty, b),
              ab, ('link', 0, 1, ab), ('link', 1, 0, ab),
              ('link', 1, 0, ('link', 0, 1, ab))):
        assert check(t, (0, 1), raw, True) == check(t, (0, 1), Counter())
    # Repeated occurrences of a live matrix cell must also agree when set.
    repeated = ('link', 0, 1, ab)
    assert check(repeated, (0, 1, 0), raw, True) == {frozenset(), frozenset({('a', 'b')})}
    assert raw['inconsistent repeats'] and raw['unsupported']
    print('raw controls', dict(sorted(raw.items())))

    stats = Counter()
    palette = (2, 0, 1, 2)
    chain = ('link', 1, 2, ('fork', ('link', 0, 1, ab), c))
    shortcut = ('link', 0, 2, ('link', 0, 2, chain))
    assert check(chain, palette, stats) == check(shortcut, palette, stats)
    assert check(('link', 2, 0, shortcut), palette, stats) == set()
    # The right pair is recoloured before meeting the left pair.
    twins = ('paint', 1, 0, ab)
    other = ('paint', 0, 2, ('fork', c, d))
    square = ('link', 0, 2, ('fork', twins, other))
    assert len(check(square, palette, stats)) == 5
    assert check(('fork', empty, ('fork', square, empty)), palette, stats)
    assert check(('fork', a, d), palette, stats) == {frozenset()}
    assert stats['fork capacity'] and stats['paint capacity']
    print('special terms', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    forward()
    controls()
