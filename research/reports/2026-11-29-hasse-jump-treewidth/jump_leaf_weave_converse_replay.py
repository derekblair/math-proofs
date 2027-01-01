"""Exercise comparison, padding and the simultaneous advance argument.

The finite universe has two masks, two loads and at most two forks.
Check comparisons against a separate enumeration of common expansions,
then align families with longer runs and opposite surviving successors.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import product


PAD = (0, 0)
DIRTY = (0, 1)
HEADS = list(product(range(2), repeat=2))


@cache
def trees(forks):
    if not forks:
        return HEADS
    return [(*h, a, b) for i in range(forks)
            for h, a, b in product(HEADS, trees(i), trees(forks-1-i))]


def live(t):
    return t is not None and len(t) == 4


@cache
def weight(t):
    return 1 + weight(t[2]) + weight(t[3]) if live(t) else 0


@cache
def padded(t):
    return not live(t) or (padded(t[2]) and padded(t[3]) and
                           (live(t[3]) or t[3][0] != 0 or t[3][1] == 0))


@cache
def boundary(t):
    if live(t):
        return t[0] | boundary(t[2]) | boundary(t[3])
    return t[0]


def below(s, t):
    """Four comparison rules: tip, fork and the two one-sided steps."""
    if s[0] != t[0] or s[1] > t[1] or len(s) != len(t):
        return False
    if not live(s):
        return True
    return ((below(s[2], t[2]) and below(s[3], t[3])) or
            (s[3] == PAD and below(s[2], t)) or
            (t[3] == PAD and below(s, t[2])))


@cache
def expand(t, budget):
    """All trees formed by repeating any original fork, up to budget."""
    if not live(t):
        return {t}
    out = set()
    for a in expand(t[2], budget-1-weight(t[3])):
        for b in expand(t[3], budget-1-weight(a)):
            u = (*t[:2], a, b)
            out.add(u)
            while weight(u) < budget:
                u = (*t[:2], u, PAD)
                out.add(u)
    return out


def preorder(t):
    yield (len(t), t[0]), t[1]
    if live(t):
        yield from preorder(t[2])
        yield from preorder(t[3])


def expansion_pairs(universe):
    buckets = defaultdict(list)
    for t in universe:
        for u in expand(t, 4):
            key, loads = zip(*preorder(u))
            buckets[key].append((t, loads))
    return {(s, t) for bucket in buckets.values()
            for s, a in bucket for t, b in bucket
            if all(i <= j for i, j in zip(a, b))}


@cache
def follows(p):
    """Enumerate the ordered successor pairs of an incoming slot."""
    if not live(p):
        return [(None, None)]
    pairs = [(p, None), (None, p), (p[2], p[3])]
    if p[3] == PAD:
        pairs.extend([(p[2], None), (None, p[2])])
    return pairs


def matches(p, t):
    return not live(t) if p is None else below(p, t)


def slot_le(p, q):
    return p is q if p is None or q is None else below(p, q)


@cache
def copies(p, t):
    return [a for a, b in follows(p) if b is None and
            (a is not None) == live(t) and matches(a, t)]


@cache
def extra(p, t):
    return [a for a in copies(p, t) if weight(a) < weight(p) and live(t)]


@cache
def advances(p, x, y):
    return any(slot_le(a, x) and slot_le(b, y) for a, b in follows(p))


def branches(t):
    # Enumerate every ordered pair with the given expansion and a
    # good right tail. A sole right survivor moves to the left.
    if not live(t):
        yield None, None
    elif t[3] == PAD:
        yield t[2], None
        if padded(t[2]) and (live(t[2]) or t[2][0]):
            yield None, t[2]
    elif padded(t[3]) and (live(t[3]) or t[3][0]):
        yield t[2], t[3]


def comparisons():
    stats = Counter()
    universe = sum((trees(i) for i in range(3)), [])
    stats['targets'] = len(universe)
    stats['padded'] = sum(bool(padded(t)) for t in universe)
    common = expansion_pairs(universe)
    stats['common expansions'] = len(common)
    lower, upper = defaultdict(set), defaultdict(set)
    for t in universe:
        clean = padded(t)
        for s in universe:
            if below(s, t):
                assert (s, t) in common and boundary(s) == boundary(t)
                lower[t].add(s)
                upper[s].add(t)
                stats['comparisons'] += 1
            elif clean:
                assert (s, t) not in common
    for t in universe:
        for s, u in product(lower[t], upper[t]):
            if padded(u):
                assert s in lower[u]
                stats['padded compositions'] += 1
            elif s not in lower[u]:
                stats['failed unpadded compositions'] += 1
        for p in lower[t] | ({None} if not live(t) else set()):
            assert any(weight(q) <= weight(p) for q in copies(p, t))
            for x, y in branches(t):
                stats['advance checks'] += 1
                if not advances(p, x, y):
                    assert extra(p, t)
                    stats['forced extra copies'] += 1
    # A positive load on an empty right tip breaks transitivity.
    s = (0, 0, (1, 0), PAD)
    t, u = (0, 0, s, PAD), (0, 0, s, DIRTY)
    assert padded(s) and padded(t) and not padded(u)
    assert below(s, t) and below(t, u) and not below(s, u)
    assert (s, u) in common
    # Counting the zero right tip as an active second child instead
    # of padding defeats the advance lemma even on a padded target.
    assert matches(s, t) and not extra(s, t)
    assert not advances(s, s, PAD) and advances(s, s, None)
    assert stats['failed unpadded compositions'] and stats['forced extra copies']
    print(dict(sorted(stats.items())))


def alignment():
    stats = Counter()
    # Three possible live patterns, plus a terminal. Include a target
    # stretched relative to its input, forcing an advance that repeats p.
    a, b = (1, 1), (2, 1)
    core = (0, 1, a, PAD)
    patterns = [(core, a, None), (core, None, a),
                ((0, 1, a, b), a, b), ((0, 1), None, None),
                (core, core, None)]
    cases = []
    for j, (p, x, y) in enumerate(patterns):
        t = (0, 1, core, PAD) if j == 4 else p
        assert (x, y) in branches(t)
        for length in range(4 if j < 3 else 1):
            if length:
                p = (0, length % 2, p, PAD)
            assert matches(p, t)
            cases.append((p, t, x, y))
    for m in range(7):
        for lengths in product(range(4), repeat=m):
            # Rotate the active directions. For a terminal and a stretched
            # target append one waiting input of each type in a second run.
            live_cases = [cases[4*(i % 3) + r] for i, r in enumerate(lengths)]
            for family in (live_cases, live_cases + cases[-2:]):
                p = [a[0] for a in family]
                initial = sum(map(weight, p))
                steps = 0
                while True:
                    strict = [extra(z, t) for z, (_, t, _, _) in zip(p, family)]
                    if not any(strict):
                        break
                    j = next(i for i, opts in enumerate(strict) if opts)
                    q = [strict[i][0] if i == j else z if live(t) else None
                         for i, (z, (_, t, _, _)) in enumerate(zip(p, family))]
                    for u, v, (_, t, _, _) in zip(p, q, family):
                        assert v in copies(u, t)
                    assert sum(map(weight, q)) < sum(map(weight, p))
                    p = q
                    steps += 1
                assert steps == sum(lengths) <= initial
                assert all(advances(z, x, y) for z, (_, _, x, y) in zip(p, family))
                stats['families'] += 1
                stats['copy rounds'] += steps
                stats['unequal lengths'] += len(set(lengths)) > 1
    print(dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    comparisons()
    alignment()
