"""Finite tests of cuts and marked colour summaries for required bumps.

D is an acyclic presentation, possibly with shortcuts. S is a relation
of required arcs. A linear extension may have additional bumps.
"""

from collections import Counter
from itertools import combinations, permutations, product


def subsets(items):
    items = tuple(items)
    for k in range(len(items) + 1):
        for chosen in combinations(items, k):
            yield frozenset(chosen)


def presentations(n):
    for d in subsets(combinations(range(n), 2)):
        for s in subsets(d):
            yield d, s


def closed_reach(n, arcs):
    """Intersect all forward-closed sets containing each starting point."""
    rows = [(1 << n) - 1] * n
    for cut in range(1 << n):
        if any(cut >> u & 1 and not cut >> v & 1 for u, v in arcs):
            continue
        for u in range(n):
            if cut >> u & 1:
                rows[u] &= cut
    return {(x, y) for x, y in product(range(n), repeat=2) if rows[x] >> y & 1}


def root(n, d, s):
    reach = closed_reach(n, d)
    if any((y, x) in reach for x, y in d):
        return False
    covers = {(x, y) for x, y in reach if x != y and not any(
        z != x and z != y and (x, z) in reach and (z, y) in reach for z in range(n))}
    if not s <= covers or any(len({e[i] for e in s}) < len(s) for i in (0, 1)):
        return False
    augmented = closed_reach(n, d | {(y, x) for x, y in s})
    return all((y, x) not in augmented for x, y in covers - s)


def extensions(n, d):
    """All realizable subsets, directly from the consecutive presentation arcs."""
    found = set()
    for order in permutations(range(n)):
        if all(order.index(x) < order.index(y) for x, y in d):
            found.update(subsets(d.intersection(zip(order, order[1:]))))
    return found


def exhaustive():
    dags = tests = accepted = 0
    for n in range(6):
        for d in subsets(combinations(range(n), 2)):
            dags += 1
            possible = extensions(n, d)
            for s in subsets(d):
                tests += 1
                ok = root(n, d, s)
                assert ok == (s in possible), (n, d, s)
                accepted += ok
    print("forward DAGs", dags, "selections", tests, "accepted", accepted)


def probes():
    chain = {(0, 1), (1, 2)}
    triangle = chain | {(0, 2)}
    # A test on every unused presentation arc would reject this chain.
    assert (2, 0) in closed_reach(3, triangle | {(1, 0), (2, 1)})
    square = set(product((0, 1), (2, 3)))
    matching = {(0, 2), (1, 3)}
    assert (3, 0) not in closed_reach(4, square)
    assert (3, 0) in closed_reach(4, square | {(2, 0), (3, 1)})
    return [
        (3, triangle, chain, True),
        (4, square, matching, False),
        (3, chain, {(0, 2)}, False),
        (3, {(0, 1)}, {(1, 2)}, False),
        (2, {(0, 1)}, {(1, 0)}, False),
        (1, set(), {(0, 0)}, False),
        (1, {(0, 0)}, set(), False),
        (3, chain | {(2, 0)}, set(), False),
    ]


def summary(depth, colours, d, s):
    """A base record and the set of all one-bit extensions, recursively."""
    counts = Counter(colours)
    many = frozenset(c for c in counts if counts[c] >= 2)

    def project(arcs):
        return frozenset((colours[x], colours[y]) for x, y in arcs)

    base = (frozenset(counts), many, project(d), project(s))
    if not depth:
        return base, frozenset()
    return base, frozenset(
        summary(depth - 1, tuple(2*c + b for c, b in zip(colours, bits)), d, s)
        for bits in product(range(2), repeat=len(colours)))


def merge(left, right):
    (a, many, d, s), ls = left
    (b, more, e, t), rs = right
    base = (a | b, many | more | (a & b), d | e, s | t)
    return base, frozenset(merge(x, y) for x in ls for y in rs)


def update(state, rename, add_d, add_s, level=0):
    """Rectangles see old colours. Appended marker bits survive relabelling."""
    (used, many, d, s), children = state

    def image(x):
        return (rename[x >> level] << level) | (x & ((1 << level) - 1))

    def arcs(old, rect):
        extra = {(x, y) for x in used for y in used if (x >> level, y >> level) in rect}
        return frozenset((image(x), image(y)) for x, y in old | extra)

    counts = Counter(map(image, used))
    repeated = frozenset(map(image, many)) | frozenset(c for c in counts if counts[c] > 1)
    base = (frozenset(counts), repeated, arcs(d, add_d), arcs(s, add_s))
    return base, frozenset(update(child, rename, add_d, add_s, level + 1) for child in children)


def singletons(state):
    for child in state[1]:
        used, many, _, _ = child[0]
        if sum(c & 1 for c in used) == 1 and not any(c & 1 for c in many):
            yield child


def overlaps(state, x, y):
    return any(c & x and c & y for c in state[0][0])


def arc(arcs, x, y):
    return any(a & x and b & y for a, b in arcs)


def reaches(state, x, y, reverse=False):
    """Check every extension separating the two singleton markers."""
    for child in state[1]:
        if not overlaps(child, 2*x, 1) or overlaps(child, 2*y, 1):
            continue
        _, _, d, s = child[0]
        if any(a & 1 and not b & 1 for a, b in d):
            continue
        if reverse and any(b & 1 and not a & 1 for a, b in s):
            continue
        return False
    return True


def accept(state):
    """Decide from four layers alone, with no access to vertex names."""
    for one in singletons(state):
        for two in singletons(one):
            # Newest marker occupies the low bit.
            _, _, d, s = two[0]
            if arc(d, 2, 1) and reaches(two, 1, 2):
                return False
            selected = arc(s, 2, 1)
            cover = not overlaps(two, 2, 1) and reaches(two, 2, 1)
            for three in singletons(two):
                chosen = three[0][3]
                if not overlaps(three, 2, 1) and (
                        arc(chosen, 4, 2) and arc(chosen, 4, 1) or
                        arc(chosen, 2, 4) and arc(chosen, 1, 4)):
                    return False
                if (cover and not overlaps(three, 4, 1) and not overlaps(three, 2, 1)
                        and reaches(three, 4, 1) and reaches(three, 1, 2)):
                    cover = False
            if selected and not cover:
                return False
            if cover and not selected and reaches(two, 1, 2, reverse=True):
                return False
    return True


def check_roots():
    cases = 0
    for n in range(4):
        for d, s in presentations(n):
            expected = s in extensions(n, d)
            for colours in {(0,)*n, tuple(i % 2 for i in range(n))}:
                assert accept(summary(4, colours, d, s)) == expected, (colours, d, s)
                cases += 1
    for n, d, s, expected in probes():
        s = frozenset(s)
        assert (s in extensions(n, d)) == root(n, d, s) == expected
        assert accept(summary(4, (0,)*n, d, s)) == expected
    print("four-layer roots", cases, "special probes", len(probes()))


def coloured(n, depth):
    for d, s in presentations(n):
        for c in product(range(2), repeat=n):
            yield c, d, s, summary(depth, c, d, s)


def check_union(depth, limit):
    cases = 0
    for n in range(limit + 1):
        for m in range(limit + 1 - n):
            for a, d, s, left in coloured(n, depth):
                for b, e, t, right in coloured(m, depth):
                    graph = d | {(x+n, y+n) for x, y in e}
                    marks = s | {(x+n, y+n) for x, y in t}
                    expected = summary(depth, a+b, graph, marks)
                    assert merge(left, right) == expected, (a, b, d, s, e, t)
                    cases += 1
    print("depth", depth, "unions", cases)


def check_updates(depth, limit, rectangles):
    cases = 0
    for n in range(limit + 1):
        for c, d, s, state in coloured(n, depth):
            for rename in product(range(2), repeat=2):
                new = tuple(rename[x] for x in c)
                for r, t in product(rectangles, repeat=2):
                    graph = d | {(x, y) for x, y in product(range(n), repeat=2)
                                 if (c[x], c[y]) in r}
                    marks = s | {(x, y) for x, y in product(range(n), repeat=2)
                                 if (c[x], c[y]) in t}
                    expected = summary(depth, new, graph, marks)
                    assert update(state, rename, r, t) == expected, (c, d, s, rename, r, t)
                    cases += 1
    print("depth", depth, "updates", cases)


def port_colours(vertices):
    return tuple(4*k + 2*incoming + outgoing for k, incoming, outgoing in vertices)


def capacity(state):
    used, many, _, _ = state[0]
    for bit in (1, 2):
        labels = [c >> 2 for c in used if c & bit]
        if len(set(labels)) < len(labels) or any(c & bit for c in many):
            return False
    return True


def splice(left, right, requests):
    """A request names the source side, source label and destination label."""
    def tag(child, side):
        return update(child, {c: 2*c + side for c in child[0][0]}, set(), set())

    tagged = merge(tag(left, 0), tag(right, 1))
    # The low bits of a tagged colour are incoming, outgoing, side.
    used = tagged[0][0]
    pairs = {(x, y) for x in used for y in used if (x ^ y) & 1 and x & 2 and y & 4
             and (x & 1, x >> 3, y >> 3) in requests}
    live = {(x & 1, x >> 3, y >> 3) for x, y in pairs}
    new = {c: c >> 1 for c in used}
    for x, y in pairs:
        new[x] &= ~1
        new[y] &= ~2
    # A dangling entry does nothing to the raw graph, but fails the guard.
    return update(tagged, new, set(), pairs), live == requests


def explicit_splice(a, b, requests):
    """Find the actual vertices for each entry before clearing any flags."""
    fresh = set()
    live = True
    for side, source, target in requests:
        sources = [x for x, (k, _, out) in enumerate(a+b)
                   if (x >= len(a)) == side and k == source and out]
        targets = [y for y, (k, inc, _) in enumerate(a+b)
                   if (y >= len(a)) != side and k == target and inc]
        if not sources or not targets:
            live = False
        fresh.update(product(sources, targets))
    after = [(k, inc and not any(y == z for _, y in fresh),
              out and not any(x == z for x, _ in fresh))
             for z, (k, inc, out) in enumerate(a+b)]
    fits = all(sum(v[i] for v in after if v[0] == k) <= 1
               for k, _, _ in after for i in (1, 2))
    closed = not any(inc or out for _, inc, out in after)
    return port_colours(after), fresh, live, fits, closed


def check_ports():
    tally = Counter()

    def compare(depth, a, b, labels, d=frozenset(), s=frozenset()):
        # The non-singleton probes may already have arcs in the left child.
        left = summary(depth, port_colours(a), d, s)
        right = summary(depth, port_colours(b), set(), set())
        assert capacity(left) and capacity(right)
        before = capacity(merge(left, right))
        for req in subsets(product(range(2), range(labels), range(labels))):
            actual, live = splice(left, right, req)
            colours, cross, complete, fits, closed = explicit_splice(a, b, req)
            assert actual == summary(depth, colours, d, s | cross), (a, b, req)
            assert live == complete and capacity(actual) == fits
            # Child capacity makes each supported entry a unique pair.
            assert live == (len(cross) == len(req))
            assert (not any(c & 3 for c in actual[0][0])) == closed
            tally["tested"] += 1
            if not live:
                tally["dangling"] += 1
            elif not fits:
                tally["over capacity"] += 1
            else:
                tally["support and capacity"] += 1
                tally["rescued by consumption"] += not before
                tally["closed among passes"] += closed

    # Every flag combination and both true/false directions at one label.
    for i, j, k, l in product(range(2), repeat=4):
        compare(4, [(0, i, j)], [(0, k, l)], 1)
    # Every pair of two-label matrices, including simultaneous uses of a slot.
    both = [(0, 1, 1), (1, 1, 1)]
    compare(1, both, both, 2)
    compare(1, [(0, 1, 0), (1, 0, 1)], both, 2, {(0, 1)}, {(0, 1)})
    compare(1, [], both, 2)
    assert tally["dangling"] and tally["over capacity"] and tally["rescued by consumption"]
    print("port transitions", dict(tally))


if __name__ == "__main__":
    exhaustive()
    check_roots()
    check_union(2, 3)
    check_union(4, 2)
    check_updates(2, 2, list(subsets(product(range(2), repeat=2))))
    check_updates(4, 2, [set(), {(0, 1)}, {(1, 0), (0, 0)}])
    check_ports()
