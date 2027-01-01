"""Exercise sparse colour records, four Boolean marks and grouped prefix queries.

Only the comparisons at the end use named vertices or an explicit graph.
The counter keeps both directions of the distinct-vertex colour relation.
"""

from collections import Counter
from itertools import product

from jump_annotation_cuts_replay import explicit_splice, subsets, summary
from jump_annotation_words_replay import feasible, named
from jump_binary_index_replay import encode, scan, value


EMPTY = frozenset()
BITS = (False, True)


def initial(colour=None, depth=4):
    used = EMPTY if colour is None else frozenset([colour])
    inner = EMPTY
    if depth:
        choices = [None] if colour is None else [(colour, bit) for bit in BITS]
        inner = frozenset(initial(c, depth-1) for c in choices)
    return (used, EMPTY, EMPTY, EMPTY), inner


def merge(left, right):
    (a, apart, d, s), ls = left
    (b, other, e, t), rs = right
    distinct = apart | other | frozenset(product(a, b)) | frozenset(product(b, a))
    return (a | b, distinct, d | e, s | t), frozenset(merge(x, y) for x in ls for y in rs)


def update(state, rename, insert_d=EMPTY, insert_s=EMPTY):
    """Insert rectangles on old colours, including pairs of the same colour."""
    def change(node, old, new):
        (used, apart, d, s), children = node

        def image(pairs, insert=EMPTY):
            if insert:
                pairs |= frozenset((x, y) for x, y in product(used, repeat=2)
                                   if (old[x], old[y]) in insert)
            return frozenset((new[x], new[y]) for x, y in pairs)

        base = (frozenset(new[x] for x in used), image(apart),
                image(d, insert_d), image(s, insert_s))
        if not children:
            return base, EMPTY
        unmark = {(x, b): old[x] for x in used for b in BITS}
        marked = {(x, b): (new[x], b) for x in used for b in BITS}
        return base, frozenset(change(t, unmark, marked) for t in children)

    return change(state, {c: c for c in rename}, rename)


def capacity(state):
    return not any(a[0] == b[0] and (a[1] and b[1] or a[2] and b[2])
                   for a, b in state[0][1])


def closed(state):
    return not any(inc or out for _, inc, out in state[0][0])


def tag(state, side):
    return update(state, {c: (side, c) for c in state[0][0]})


def splice(tagged, requests):
    used = tagged[0][0]
    pairs = frozenset((x, y) for x, y in product(used, repeat=2)
                      if x[0] != y[0] and x[1][2] and y[1][1]
                      and (x[0], x[1][0], y[1][0]) in requests)
    supported = {(x[0], x[1][0], y[1][0]) for x, y in pairs} == requests
    heads = {y for _, y in pairs}
    tails = {x for x, _ in pairs}
    consume = {}
    for c in used:
        label, inc, out = c[1]
        consume[c] = label, inc and c not in heads, out and c not in tails
    return update(tagged, consume, insert_s=pairs), supported


def points(state):
    for child in state[1]:
        used, apart, _, _ = child[0]
        if any(x[1] for x in used) and not any(x[1] and y[1] for x, y in apart):
            yield child


def reaches(state, src, dst, reverse=False):
    for (used, _, d, s), _ in state[1]:
        if (any(mark and src(c) for c, mark in used)
                and not any(mark and dst(c) for c, mark in used)
                and not any(a[1] and not b[1] for a, b in d)
                and not (reverse and any(b[1] and not a[1] for a, b in s))):
            return False
    return True


def before(state, x, y):
    return not any(x(c) and y(c) for c in state[0][0]) and reaches(state, x, y)


def edge(pairs, x, y):
    return any(x(a) and y(b) for a, b in pairs)


def check_pair(two):
    def x(c):
        return c[0][1]

    def newest(c):
        return c[1]

    y = newest

    def old_x(c):
        return x(c[0])

    def old_y(c):
        return y(c[0])

    _, _, d, s = two[0]
    if edge(d, x, y) and reaches(two, y, x):
        return False
    selected = edge(s, x, y)
    cover = before(two, x, y)
    for three in points(two):
        # The newest mark now names z. The first two moved one field deeper.
        z = newest
        used, _, _, arcs = three[0]
        if not any(old_y(c) and z(c) for c in used):
            if edge(arcs, old_x, old_y) and edge(arcs, old_x, z):
                return False
            if edge(arcs, old_y, old_x) and edge(arcs, z, old_x):
                return False
        if cover and before(three, old_x, z) and before(three, z, old_y):
            cover = False
    return cover if selected else not (cover and reaches(two, y, x, reverse=True))


def accept(state):
    return all(check_pair(two) for one in points(state) for two in points(one))


def table(term, palette, prefix, terminal=True):
    """Enumerate supported panels, dropping failed rows and final open slots early."""
    def compatible(word):
        return prefix[:len(word)] == word[:len(prefix)]

    rows = Counter()
    match term:
        case ('empty',):
            rows[initial(), 0] = 1
            return 0, rows
        case ('leaf', _, i):
            for inc, out in product(BITS, repeat=2):
                if compatible((inc, out)):
                    rows[initial((i, inc, out)), int(out)] += 1
            return 2, rows
        case ('fork', left, right):
            n, ls = table(left, palette, prefix, False)
            m, rs = table(right, palette, prefix[n:], False)
            cells = tuple(product(BITS, palette, palette))
            pinned = tuple(zip(cells, prefix[n+m:]))
            for ((a, i), u), ((b, j), v) in product(ls.items(), rs.items()):
                used = [(side, c) for side, state in zip(BITS, (a, b)) for c in state[0][0]]
                live = {(r, x, y) for r, (x, _, out) in used for s, (y, inc, _) in used
                        if r != s and out and inc}
                tagged = None
                for requests in subsets(live):
                    if any((c in requests) != bit for c, bit in pinned):
                        continue
                    if terminal and any(
                            (out and not any(r == side and x == k for r, x, _ in requests))
                            or (inc and not any(r != side and y == k for r, _, y in requests))
                            for side, (k, inc, out) in used):
                        continue
                    if tagged is None:
                        tagged = merge(tag(a, False), tag(b, True))
                    result, supported = splice(tagged, requests)
                    assert supported and (not terminal or closed(result))
                    if capacity(result):
                        rows[result, i+j] += u*v
            return n + m + len(cells), rows
        case (op, i, j, child):
            assert op in ('paint', 'link')
            width, source = table(child, palette, prefix, terminal)
            # Each row has only one consumer. Release it after the unary step.
            while source:
                (state, size), count = source.popitem()
                used = state[0][0]
                rename = {c: (j, *c[1:]) if op == 'paint' and c[0] == i else c for c in used}
                arcs = frozenset((x, y) for x, y in product(used, repeat=2)
                                 if op == 'link' and x[0] == i and y[0] == j)
                result = update(state, rename, insert_d=arcs)
                if capacity(result):
                    rows[result, size] += count
            return width, rows


def project(state, depth=0):
    """Read the older record, with only the repeated colours, at every layer."""
    def encode(c):
        flags = 0
        for i in range(depth):
            c, bit = c
            flags |= bit << i
        label, inc, out = c
        return ((4*label + 2*inc + out) << depth) | flags

    def pairs(edges):
        return frozenset((encode(a), encode(b)) for a, b in edges)

    (used, apart, d, s), children = state
    base = (frozenset(map(encode, used)), frozenset(encode(a) for a, b in apart if a == b),
            pairs(d), pairs(s))
    return base, frozenset(project(child, depth+1) for child in children)


def check_ports():
    stats = Counter()
    for a, b, c, d in product(BITS, repeat=4):
        x, y = (0, a, b), (0, c, d)
        tagged = merge(tag(initial(x), False), tag(initial(y), True))
        for req in subsets([(False, 0, 0), (True, 0, 0)]):
            result, supported = splice(tagged, req)
            colours, cross, guard, fits, shut = explicit_splice([x], [y], req)
            assert (supported, capacity(result), closed(result)) == (guard, fits, shut)
            assert project(result) == summary(4, colours, set(), cross)
            stats['splices'] += 1
            stats['unsupported'] += not guard
            stats['capacity failures after guard'] += guard and not fits
            passed = supported and capacity(result) and closed(result) and accept(result)
            assert passed == (not req and not any((a, b, c, d)))
            stats['passed'] += passed
    print('explicit graph and earlier four-layer record', dict(stats))


def check_unpruned():
    """Keep failures in the key and apply the link to the grouped fork rows."""
    palette = (0, 1, 0)
    term = ('link', 0, 1, ('fork', ('leaf', 'a', 0), ('leaf', 'b', 1)))
    labels, arcs, blank = named(term, palette, set())
    answers = [(named(term, palette, s)[2], len(s)) for s in feasible(labels, arcs)]
    selected = named(term, palette, {('a', 'b')})[2]
    assert len(answers) == 2 and len(blank) == 22
    # Positions 4 and 6 refer to the same cell. An inconsistent prefix
    # has no parses. An overlong prefix excludes all parses at the root.
    probes = [(), blank[:2], selected[:2], selected, blank[:6] + (True,), blank + (False,)]
    grouped = {p: Counter() for p in probes}
    ordered = list(product(BITS, palette, palette))
    for flags in product(BITS, repeat=4):
        x, y = (0, *flags[:2]), (1, *flags[2:])
        tagged = merge(tag(initial(x), False), tag(initial(y), True))
        for requests in subsets(set(ordered)):
            word = flags + tuple(cell in requests for cell in ordered)
            result, guard = splice(tagged, requests)
            key = (result, guard and capacity(result), flags[1] + flags[3])
            for p in probes:
                if p[:len(word)] == word[:len(p)]:
                    grouped[p][key] += 1
    assert sum(grouped[()].values()) == 2**12
    assert not grouped[probes[-2]]
    assert sum(grouped[probes[-1]].values()) == 1
    for p, rows in grouped.items():
        root = Counter()
        for (state, valid, j), count in rows.items():
            used = state[0][0]
            link = {(a, b) for a, b in product(used, repeat=2) if a[0] == 0 and b[0] == 1}
            result = update(state, {a: a for a in used}, insert_d=link)
            passed = (len(p) <= len(blank) and valid and capacity(result)
                      and closed(result) and accept(result))
            root[j if passed else None] += count
        assert sum(root.values()) == sum(rows.values())
        failures = root.pop(None, 0)
        assert root == Counter(j for w, j in answers if w[:len(p)] == p)
        if not p:
            assert failures == 4094 and root == Counter({0: 1, 1: 1})
            print('unpruned fork', len(rows), 'rows,', failures, 'failures,', len(probes), 'queries')


def check_indices():
    """Use 2n+1 reply bits. Order each column independently by the full words."""
    stats = Counter()
    a, b = ('leaf', 'a', 0), ('leaf', 'b', 1)
    twins = ('paint', 1, 0, ('fork', a, b))
    for t in (('link', 0, 1, ('fork', a, b)),
              ('link', 0, 1, ('fork', twins, ('leaf', 'c', 1)))):
        palette = (0, 1)
        labels, arcs, blank = named(t, palette, set())
        columns = {}
        for selection in feasible(labels, arcs):
            word = named(t, palette, selection)[2]
            columns.setdefault(len(selection), []).append(word)
        cache = {}

        def reply(prefix, j):
            if prefix not in cache:
                width, rows = table(t, palette, prefix)
                assert width == len(blank)
                bins = Counter()
                for (state, size), count in rows.items():
                    if closed(state) and accept(state):
                        bins[size] += count
                cache[prefix] = bins
                stats['distinct term-prefix pairs'] += 1
            bits = encode(cache[prefix][j], 2*len(labels)+1)
            assert len(bits) == 2*len(labels)+1
            return bits

        def walk(j, payload, seek):
            prefix, lower = (), ()
            for i in range(len(blank)):
                boundary, _ = scan(lower, reply(prefix + (False,), j))
                right = scan(boundary, payload)[1] if seek else payload[i]
                if right:
                    lower = boundary
                prefix += (right,)
                stats['zero-branch calls'] += 1
            return prefix, value(lower)

        for j, words in columns.items():
            assert len(words) == len(set(words)) == value(reply((), j))
            for index, word in enumerate(sorted(words)):
                assert walk(j, word, False) == (word, index)
                assert walk(j, encode(index), True) == (word, index)
                stats['round trips'] += 1
                stats['nonzero indices'] += index != 0
    assert stats['nonzero indices']
    print('binary indexing', dict(stats))


def check_tables():
    stats = Counter()

    def histogram(t, palette, p, length):
        width, rows = table(t, palette, p)
        assert width == length
        actual = Counter()
        if len(p) > width:
            stats['overlong'] += 1
            return actual
        for (state, size), count in rows.items():
            if closed(state) and accept(state):
                actual[size] += count
                stats['accepted rows'] += 1
                stats['merged rows'] += count > 1
        return actual

    def compare(t, palette, probes=None):
        labels, arcs, blank = named(t, palette, set())
        answers = [(named(t, palette, s)[2], len(s)) for s in feasible(labels, arcs)]
        stats['terms'] += 1
        if probes is None:
            probes = {(), blank + (False,)}
            for word, _ in answers:
                for i, bit in enumerate(word):
                    probes.add(word[:i+1])
                    probes.add(word[:i] + (not bit,))
        for p in probes:
            expected = Counter(j for w, j in answers if w[:len(p)] == p)
            actual = histogram(t, palette, p, len(blank))
            assert actual == expected, (t, p, actual, expected)
            stats['histograms'] += 1
            stats['zero'] += not actual

    a, b, c = [('leaf', x, i) for i, x in enumerate('abc')]
    ab = ('fork', a, b)
    compare(('empty',), (0,))
    compare(('fork', a, ('empty',)), (0,))
    compare(('fork', a, ('leaf', 'b', 0)), (0,))
    for i, j in ((0, 1), (1, 0)):
        compare(('link', i, j, ab), (0, 1, 0))
    compare(('link', 1, 0, ('link', 0, 1, ab)), (0, 1))
    # A shortcut may be unused on a selected path, but cannot itself be a bump.
    chain = ('link', 1, 2, ('fork', ('link', 0, 1, ab), c))
    shortcut = ('link', 0, 2, chain)
    palette = (2, 0, 1)
    probes = [named(shortcut, palette, s)[2] for s in (
        {('a', 'b'), ('b', 'c')}, {('a', 'c')}, {('a', 'c'), ('b', 'c')})]
    compare(shortcut, palette, [(False, True), *probes])
    # Equal old labels after a paint. A prefix fixing a's flags separates the choices.
    twins = ('paint', 1, 0, ab)
    t = ('link', 0, 1, ('fork', twins, ('leaf', 'c', 1)))
    assert not stats['merged rows']
    compare(t, (0, 1), [(), (False, False), (False, True)])
    assert stats['merged rows'] == 1
    print('permutation comparison', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    check_ports()
    check_unpruned()
    check_tables()
    check_indices()
