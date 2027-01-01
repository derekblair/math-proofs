"""Boundary traces, conditioned counts and paired-bit unranking.

Use the distinct-component search only to construct expected answers.
This replay omits illegal keys (a failed local test persists under joins).
It keeps the trace operations and the four inclusion-exclusion counters.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from jump_leaf_adhesion_replay import graph
from jump_leaf_guide_replay import check, pairs
from jump_width_holes_replay import components, neighbourhood
from jump_width_profiles_replay import bits, subsets


def marks(s):
    return s.bit_count(), s


def plus(a, b, bag):
    i, x = a
    j, y = b
    return i+j-(x & y).bit_count(), x | (y & bag)


def side(adj, x):
    return frozenset((d, bool(d), d != x) for d in subsets(x, 0)
                     if not neighbourhood(adj, d) & (x ^ d))


def whole(traces):
    return any(i for _, i, _ in traces) and not any(i and j for _, i, j in traces)


def join(p, q, bag, common):
    return frozenset(((a | b) & bag, i or k, j or h)
                     for a, i, j in p for b, k, h in q if not (a ^ b) & common)


def vector(z):
    s, x, y = z
    return s | x, s | y


def counter(adj, tree, u, blocks, k, b, stats, expect):
    @cache
    def initial(bag, c):
        out = []
        for assignment in product(range(4), repeat=bag.bit_count()):
            s, x, y = colour = tuple(sum(v for v, a in zip(bits(bag), assignment) if a == j)
                                     for j in range(3))
            if (s | x | y) & ~u or s.bit_count() > k:
                continue
            left, right = (neighbourhood(adj, d) & bag & u for d in (x, y))
            if (left | right) & ~s:
                continue
            charges = marks(s), marks(s & ~c), marks(s & left), marks(s & right)
            out.append((colour, charges, side(adj, x), side(adj, y)))
        return tuple(out)

    def sweep(t, c, fixed):
        bag = t[0]
        rows = Counter(key for key in initial(bag, c)
                       if all(not bag & v or bool(vector(key[0])[a] & v) == value
                              for v, a, value in fixed))
        for child in t[1:]:
            common = bag & child[0]
            other = sweep(child, c, fixed)
            out = Counter()
            for (z, costs, p, q), i in rows.items():
                for (w, terms, r, s), j in other.items():
                    if any((a ^ b) & common for a, b in zip(z, w)):
                        continue
                    charge = tuple(plus(a, b, bag) for a, b in zip(costs, terms))
                    if charge[0][0] <= k:
                        out[z, charge, join(p, r, bag, common), join(q, s, bag, common)] += i*j
            rows = out
        return rows

    @cache
    def ask(fixed):
        stats['conditioned counts'] += 1
        total = 0
        for c in (None, *blocks):
            rows = sweep(tree, c or 0, fixed)
            for (_, marks4, p, q), weight in rows.items():
                size, outside, left, right = (a for a, _ in marks4)
                if not (left == right == size and whole(p) and whole(q)):
                    continue
                if (size <= 3*b if c is None else size > 3*b and outside <= b):
                    total += weight
        assert total == sum(all(bool(vector(z)[a] & v) == value
                                for v, a, value in fixed) for z in expect)
        return total
    return ask


def test(n, edges, tree, u, blocks, k, b, stats):
    stats['queries'] += 1
    full = (1 << n)-1
    adj = graph(full, edges)
    check(tree, full, edges, n)
    keys = list(product(bits(full), range(2)))
    expect = []
    for s in subsets(u, 0):
        if s.bit_count() > k:
            continue
        if s.bit_count() > 3*b and all((s & ~c).bit_count() > b for c in blocks):
            continue
        good = [x for x in components(adj, u ^ s) if neighbourhood(adj, x) & u == s]
        expect.extend((s, x, y) for x in good for y in good if x != y)
    expect.sort(key=lambda z: tuple(bool(vector(z)[a] & v) for v, a in keys))
    ask = counter(adj, tree, u, blocks, k, b, stats, expect)
    assert ask(()) == len(expect), (n, edges, tree, u, k, b, ask(()), expect)
    if n:
        assert ask(((1, 0, False), (1, 0, True))) == 0
    for i, z in enumerate(expect):
        stats['ranks'] += 1
        stats['charged'] += z[0].bit_count() > 3*b
        fixed = ()
        out = [0, 0]
        for v, a in keys:
            zero = ask(fixed + ((v, a, False),))
            chosen = i >= zero
            if chosen:
                i -= zero
                out[a] |= v
            fixed += ((v, a, chosen),)
        l, r = out
        assert i == 0 and (l & r, l & ~r, r & ~l) == z


def main():
    stats = Counter()
    for n in range(4):
        full = (1 << n)-1
        possible = sorted(pairs(full))
        # Duplicate edges in different branches and empty root on n=0.
        tree = (full & 3, (full,), (full & 2,))
        for r in range(len(possible)+1):
            for es in combinations(possible, r):
                for u in subsets(full, 0):
                    for k in range(n+1):
                        test(n, es, tree, u, (), k, 1, stats)
                        test(n, es, tree, u, (full & 5, full & 2), k, 0, stats)
    # Two paths joining through a boundary. Neither child alone connects
    # all three visible vertices. An isolated second side can close early.
    t = (7, (11,), (22, (22,), (32,)))
    for r in range(5):
        for es in combinations((9, 10, 18, 20), r):
            test(6, es, t, 63, (7, 56), 3, 0, stats)
    # Four internal vertices separating the two ends, one outsider.
    t = (3, (7, (11,), (19,)), (35,))
    edges = tuple(x | y for x in bits(3) for y in bits(60))
    test(6, edges, t, 63, (28, 35), 4, 1, stats)
    assert stats['charged']
    print('trace counts and every ordered rank', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
