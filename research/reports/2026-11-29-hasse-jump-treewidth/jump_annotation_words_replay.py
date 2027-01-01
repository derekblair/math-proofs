"""Compare named postorder answers with guarded runs on anonymous leaves.

The named side enumerates permutations. The word comparisons use the direct
closed-set predicate from the cuts replay. The smaller table tests use its
four-layer reports throughout, with multiplicities in place of words.
"""

from collections import Counter
from itertools import permutations, product

from jump_annotation_cuts_replay import accept, capacity, root, splice, subsets, summary, update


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


def agrees(p, word):
    return p[:len(word)] == word[:len(p)]


def panels(palette, side, p):
    cells = tuple(product((side,), palette, palette))
    return [m for m in subsets(set(cells)) if agrees(p, tuple(c in m for c in cells))]


def table(t, palette, p, terminal):
    """Return the width and a tally keyed by (four-layer state, outgoing count).

    Discard failed local checks since the validity bit can never recover.
    At the last fork, also discard open results before allocating the larger
    states. Subsequent unary steps leave every slot unchanged.
    """
    rows = Counter()
    match t:
        case ('empty',):
            rows[summary(4, (), set(), set()), 0] = 1
            return 0, rows
        case ('leaf', _, i):
            for a, b in product((False, True), repeat=2):
                if agrees(p, (a, b)):
                    state = summary(4, (4*i + 2*a + b,), set(), set())
                    rows[state, int(b)] += 1
            return 2, rows
        case ('fork', left, right):
            n, l = table(left, palette, p, False)
            m, r = table(right, palette, p[n:], False)
            k = len(palette)**2
            lr = panels(palette, 0, p[n+m:])
            rl = panels(palette, 1, p[n+m+k:])
            matrices = []
            for x, y in product(lr, rl):
                req = x | y
                used = {(s, i, 1) for s, i, _ in req} | {(1-s, j, 2) for s, _, j in req}
                matrices.append((req, used))
            for ((a, i), u), ((b, j), v) in product(l.items(), r.items()):
                slots = {(side, c >> 2, bit) for side, state in enumerate((a, b))
                         for c in state[0][0] for bit in (1, 2) if c & bit}
                for req, used in matrices:
                    if not used <= slots or (terminal and used != slots):
                        continue
                    state, live = splice(a, b, req)
                    assert live
                    if capacity(state):
                        rows[state, i+j] += u*v
            return n + m + 2*k, rows
        case (op, i, j, child):
            n, source = table(child, palette, p, terminal)
            for (state, size), count in source.items():
                colours = state[0][0]
                rename = {c: 4*j + (c & 3) if op == 'paint' and c >> 2 == i else c
                          for c in colours}
                arcs = {(a, b) for a, b in product(colours, repeat=2)
                        if op == 'link' and a >> 2 == i and b >> 2 == j}
                result = update(state, rename, arcs, set())
                if capacity(result):
                    rows[result, size] += count
            return n, rows


def histogram(t, palette, p, stats):
    width, rows = table(t, palette, p, True)
    counts = Counter()
    if len(p) > width:
        stats['overlong'] += 1
        return counts
    for (state, size), n in rows.items():
        if not any(c & 3 for c in state[0][0]) and accept(state):
            stats['accepted rows'] += 1
            stats['merged accepted rows'] += n > 1
            counts[size] += n
    return counts


def check_tables():
    stats = Counter()

    def compare(t, palette, probes=None):
        labels, arcs, blank = named(t, palette, set())
        answers = [(named(t, palette, s)[2], len(s)) for s in feasible(labels, arcs)]
        if probes is None:
            probes = {w[:i] for w, _ in answers for i in range(len(w)+1)}
            probes.add(blank + (False,))
            # Flip the second occurrence of a requested cell of a repeated row or column.
            word = next(w for w, size in answers if size == 1)
            first, second = [i for i in range(4, len(word)) if word[i]]
            assert first < second
            probes.add(word[:second] + (False,))
        for p in probes:
            expected = Counter(size for w, size in answers if w[:len(p)] == p)
            actual = histogram(t, palette, p, stats)
            assert actual == expected, (t, p, actual, expected)
            stats['histograms'] += 1
            stats['zero'] += not actual

    a, b, c = [('leaf', name, i) for name, i in zip('abc', (0, 1, 1))]
    ab = ('fork', a, b)
    for i, j in ((0, 1), (1, 0)):
        compare(('link', i, j, ab), (0, 1, 0))
    compare(('link', 1, 0, ('link', 0, 1, ab)), (0, 1), [()])
    compare(('fork', ('empty',), ('empty',)), (0,), [(), (False,)*2, (False,)*3])
    # Painting makes the two possible tails indistinguishable before meeting c.
    twins = ('paint', 1, 0, ab)
    fork = ('link', 0, 1, ('fork', twins, c))
    assert not stats['merged accepted rows']
    compare(fork, (0, 1), [(), (False, False)])
    assert stats['merged accepted rows'] == 1
    print('four-layer tables', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    forward()
    controls()
    check_tables()
