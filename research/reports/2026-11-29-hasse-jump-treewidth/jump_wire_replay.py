"""Check four-level list transitions against the sparse set implementation.

Use small pools of reports, never the full palette directory. Tuples stand
for lists, so order, repetitions and distinct names with equal residues
remain visible until the independent set comparison.
"""

from collections import Counter
from itertools import product

import jump_annotation_sparse_replay as sparse


BITS = (False, True)


def start(port, depth=4):
    used = () if port is None else (port,)
    marks = () if not depth else tuple(
        start(None if port is None else (port, bit), depth-1) for bit in BITS)
    return (used, (), (), ()), marks


def mix(s, t):
    (u, a, d, c), xs = s
    (v, b, e, h), ys = t
    apart = a+b+tuple(product(u, v))+tuple(product(v, u))
    return (u+v, apart, d+e, c+h), tuple(mix(x, y) for x, y in product(xs, ys))


def rewire(s, send, add=lambda chosen, x, y: False):
    (used, apart, arcs, chosen), children = s

    def image(pairs):
        return tuple((send(x), send(y)) for x, y in pairs)

    def extra(bit):
        return tuple((x, y) for x, y in product(used, repeat=2) if add(bit, x, y))

    base = (tuple(map(send, used)), image(apart), image(arcs+extra(False)),
            image(chosen+extra(True)))
    return base, tuple(rewire(t, lambda z: (send(z[0]), z[1]),
                              lambda b, x, y: add(b, x[0], y[0])) for t in children)


def read(s, decode):
    (used, *pairs), children = s
    base = (frozenset(map(decode, used)),
            *(frozenset((decode(x), decode(y)) for x, y in p) for p in pairs))
    return base, frozenset(read(t, lambda x: (decode(x[0]), x[1])) for t in children)


def equal_list(xs, ys, same):
    def included(a, b):
        return all(any(same(x, y) for y in b) for x in a)
    return included(xs, ys) and included(ys, xs)


def equal_store(s, t, same):
    def both(x, y):
        return same(x[0], y[0]) and same(x[1], y[1])

    def inner(x, y):
        return equal_store(x, y, lambda a, b: same(a[0], b[0]) and a[1] == b[1])

    return (equal_list(s[0][0], t[0][0], same)
            and all(equal_list(a, b, both) for a, b in zip(s[0][1:], t[0][1:], strict=True))
            and equal_list(s[1], t[1], inner))


def check_addresses(items, same, decode, missing, stats):
    # Reverse scan keeps the last representative, in its original position.
    kept = []
    for x in reversed(items):
        if not any(same(x, y) for y in kept):
            kept.insert(0, x)
    canonical = [decode(x) for x in items]
    expected = [x for i, x in enumerate(canonical) if x not in canonical[i+1:]]
    assert [decode(x) for x in kept] == expected
    assert len(kept) < len(items) and decode(missing) not in expected
    for rows in (items, kept):
        decoded = [decode(x) for x in rows]
        for x in [*items, missing]:
            hits = [int(same(y, x)) for y in rows]
            target = decode(x)
            assert hits == [int(y == target) for y in decoded]
            address = hits.index(1) if 1 in hits else len(hits)
            assert address == (decoded.index(target) if target in decoded else len(rows))
            stats['addresses'] += 1
            stats['missing'] += target not in decoded


def room(s, k):
    return not any(x[0] % k == y[0] % k and (x[1] and y[1] or x[2] and y[2])
                   for x, y in s[0][1])


def connect(left, right, p, q, k):
    def backed(mask, s, t):
        return all(any(x[0] % k == i % k and x[2] for x in s[0][0])
                   and any(y[0] % k == j % k and y[1] for y in t[0][0])
                   for i, j in mask)

    def cross(chosen, x, y):
        mask = q if x[0] else p
        return (chosen and x[0] != y[0] and x[1][2] and y[1][1]
                and any(x[1][0] % k == i % k and y[1][0] % k == j % k for i, j in mask))

    tagged = mix(rewire(left, lambda x: (False, x)), rewire(right, lambda x: (True, x)))

    def clear(x):
        label, inc, out = x[1]
        return (label, inc and not any(cross(True, y, x) for y in tagged[0][0]),
                out and not any(cross(True, x, y) for y in tagged[0][0]))

    return rewire(tagged, clear, cross), backed(p, left, right) and backed(q, right, left)


def exercise(k, stats):
    def port(x):
        return x[0] % k, x[1], x[2]

    def panel(mask):
        return frozenset((i % k, j % k) for i, j in mask)

    def same_entry(x, y):
        return x[1] == y[1] and equal_store(x[0], y[0], lambda a, b: port(a) == port(b))

    def same_mask(p, q):
        return equal_list(p, q, lambda x, y: all(a % k == b % k for a, b in zip(x, y)))

    blank = start(None)
    assert read(blank, port) == sparse.initial()
    assert read(mix(blank, blank), port) == sparse.initial()
    leaves = [start((i, inc, out)) for i, inc, out in product((0, k, k+1), BITS, BITS)]
    for leaf in leaves:
        assert read(leaf, port) == sparse.initial(port(leaf[0][0][0]))
        stats['leaves'] += 1

    ps = [(), ((0, 1),), ((k, k+1), (0, 1)), ((1, 0),), ((0, 1), (1, 0))]
    entries = [(blank, True), *((leaf, True) for leaf in leaves)]
    # Include two-slot, no-slot and mixed requests in both directions.
    for a, b in ((1, 10), (3, 11), (0, 8), (2, 9), (1, 5)):
        left, right = leaves[a], leaves[b]
        lset, rset = read(left, port), read(right, port)
        pair = mix(left, right)
        ref = sparse.merge(lset, rset)
        assert read(pair, port) == ref
        assert room(pair, k) == sparse.capacity(ref)
        assert sparse.accept(pair) == sparse.accept(ref)
        stats['merges'] += 1
        stats['collisions'] += not room(pair, k)
        used = ref[0][0]
        for collapse, link in ((False, True), (True, False), (True, True)):
            def send(x):
                return (2*k, *x[1:]) if collapse else x

            def add(bit, x, y):
                return link and x[0] % k == int(bit) % k and y[0] % k == int(not bit) % k

            rectangles = [frozenset((x, y) for x, y in product(used, repeat=2) if add(bit, x, y))
                          for bit in BITS]
            changed = rewire(pair, send, add)
            expected = sparse.update(ref, {x: port(send(x)) for x in used}, *rectangles)
            assert read(changed, port) == expected
            assert room(changed, k) == sparse.capacity(expected)
            assert sparse.accept(changed) == sparse.accept(expected)
            stats['rewrites'] += 1
            if collapse and link and len({x[0] for x in used}) > 1:
                assert expected[0][2] and expected[0][3]
                stats['old-label controls'] += 1

        tagged = sparse.merge(sparse.tag(lset, False), sparse.tag(rset, True))
        for p, q in product(ps, repeat=2):
            out, guard = connect(left, right, p, q, k)
            requests = frozenset((side, i, j) for side, mask in zip(BITS, (p, q))
                                 for i, j in panel(mask))
            expected, supported = sparse.splice(tagged, requests)
            assert read(out, port) == expected
            assert guard == supported and room(out, k) == sparse.capacity(expected)
            assert sparse.closed(out) == sparse.closed(expected)
            assert sparse.accept(out) == sparse.accept(expected)
            stats['forks'] += 1
            stats['unsupported'] += not guard
            stats['selected'] += bool(expected[0][3])
        if b == 10:
            entries.extend([(pair, False), (mix(right, left), True), (pair, True)])

    # Include a repeated child and a repeated colour under different codes.
    base, marks = leaves[0]
    duplicate = ((base[0]+((k, False, False),), *base[1:]), marks[::-1]+marks)
    entries.append((duplicate, True))
    check_addresses(entries, same_entry, lambda x: (read(x[0], port), x[1]), (blank, False), stats)
    if k > 1:
        check_addresses(ps, same_mask, panel, ((0, 0),), stats)
    else:
        check_addresses(ps[1:], same_mask, panel, (), stats)


def main():
    stats = Counter()
    for k in (1, 2, 3):
        exercise(k, stats)
    print('wire transitions', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    main()
