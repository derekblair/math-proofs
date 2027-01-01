"""Finite checks of the pair threshold, simultaneous leaf move and reduced bank.

The small table checks enumerate all keys, coalescing equal keys in first
occurrence order. The forest tests use elimination orders independently
of this table. Large rectangle checks use just the guard arithmetic.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product

from jump_bag_table_replay import accepts, automatic
from jump_blocks_replay import compatible, literal, partition
from jump_decomposition_replay import cases, exact_width
from jump_district_replay import shrink
from jump_slices_replay import words
from jump_solution_replay import reference, report_bit, width


def omitted(ns, limit):
    return {x for x, row in enumerate(ns)
            if all(len(ns[y] & ns[z]) > limit for y, z in product(row, repeat=2))}


def cover(ns, group):
    # Search all subsets of just this component in increasing order.
    for k in range(len(group) + 1):
        for c in combinations(group, k):
            if all(ns[x] <= set(c) for x in group if x not in c):
                return k
    raise AssertionError(group)


def forest(ns, order):
    # Form the elimination forest via later neighbors after fill.
    later = [set(row) for row in ns]
    for x in order:
        for y in later[x]:
            later[y] |= later[x]
            later[y] -= {y, x}
    ancestors = []
    for x in range(len(ns)):
        up = {x}
        for y in order:
            if y in up:
                up |= later[y]
        ancestors.append(up)
    assert bags(ns, ancestors) == [row | {x} for x, row in enumerate(later)]
    return ancestors


def bags(ns, up):
    for x, row in enumerate(up):
        assert x in row
        assert all(x == y or x not in up[y] for y in row)
        assert all(up[y] <= row for y in row)
        assert all(y in up[z] or z in up[y] for y, z in product(row, repeat=2))
        assert all(y in row or x in up[y] for y in ns[x])
    return [{x} | {y for y in row if any(x in up[z] for z in ns[y])}
            for x, row in enumerate(up)]


def move(ns, order, stats):
    up = forest(ns, order)
    before = bags(ns, up)
    k = max((len(row)-1 for row in before), default=0)
    leaves = omitted(ns, k)
    after = []
    for x, row in enumerate(ns):
        if x not in leaves:
            after.append(up[x] - leaves)
            continue
        assert not row & leaves and len(row) <= k
        assert any(row | {x} <= old for old in before)
        for y, z in product(row, repeat=2):
            assert any(y in up[t] for t in ns[y] & ns[z])
        after.append({x} | (set().union(*(up[y] for y in row)) - leaves))
        if len(row) > 1 and ns.count(row) == 1:
            stats['unique multineighbor leaves'] += 1
        stats['omitted'] += 1
        stats['new leaves'] += any(t != x and x in other for t, other in enumerate(up))
        stats['without large twin class'] += sum(other == row for other in ns) <= k
    for x, row in enumerate(bags(ns, after)):
        if x in leaves:
            assert row == ns[x] | {x}
        else:
            assert row <= before[x]
        assert len(row) <= k+1
    stats['forests'] += 1
    return k


def bank(ns, edges, groups, w, q, stats):
    n = len(ns)
    verts = tuple(range(n))
    ids = range(n+1)
    leaves = omitted(ns, w)
    cores = [tuple(x for x in group if x not in leaves) for group in groups]
    size = (n+1)**3 * sum(sum((len(g)+1)**e for e in range(w+2))**2 for g in cores)
    if size > 110000 or n > 5:
        return

    @cache
    def labels(b):
        owner = list(verts)
        for x, y in edges:
            if x not in b and y not in b:
                pair = (owner[x], owner[y])
                owner = [max(pair) if z in pair else z for z in owner]
        return owner

    def key(b, h, i, j):
        return (tuple(x for x in verts if x not in b and x not in h
                      and (i == n or labels(h)[x] == i) and j <= labels(b)[x]), b)

    seen = {}
    rows = []
    for group, a in product(cores, ids):
        alphabet = (a,) + group
        bs = [tuple(alphabet[i] for i in word) for word in words(len(alphabet), w+1)]
        for args in product(bs, bs, ids, ids):
            pair = key(*args)
            rows.append(seen.setdefault(pair, len(seen)))
    assert len(rows) == size and (q+1)**(w+1) <= size
    stats['banks'] += 1
    stats['rows'] += size
    stats['duplicates'] += size-len(seen)
    labels.cache_clear()
    distinct = list(seen)
    choices = [compatible(distinct, pair) if n not in pair[1] and
               len(set(pair[1])) == len(pair[1]) else [] for pair in distinct]

    def first(k, old, pair, candidates):
        root = pair[1]
        if len(root) > k+1:
            return ()
        tip = ((True, root),)
        if accepts(n, edges, k, pair, tip):
            return tip
        for i, j in candidates:
            if old[i] and old[j]:
                tape = old[i] + old[j] + ((False, root),)
                if accepts(n, edges, k, pair, tape):
                    return tape
        return ()

    for k in range(w+1):
        state, prev = [()] * len(seen), []
        for _ in ids:
            old = state
            state = [first(k, old, pair, pairs) for pair, pairs in zip(distinct, choices)]
            if size <= 64:
                full = [distinct[i] for i in rows]
                actual = [state[i] for i in rows]
                assert actual == list(literal(n, edges, k, full, prev))
                prev = actual
                stats['literal rounds'] += 1
            stats['rounds'] += 1
        tape = next((t for t in state if len(t) == 2*n+1 and
                     reference(n, edges, t) == width(t) <= k), ())
        assert bool(tape) == (k >= w) == bool(state[seen[(verts, ())]])
        stats['probes'] += 1
    guess, _ = automatic(n, edges)
    assert width(tape) == w and report_bit(n, edges, guess, w, tape)


def guard(n, m, q, w, t, retained, stats):
    limit = 5*(t+1)
    assert t <= w <= limit and w <= q <= retained <= q + q*q*limit
    factor = (limit+6)**(2*limit+8)
    amount = (retained+2)**(limit+1)
    demand = (q+1)**(w+1)
    assert demand <= amount <= factor*demand**12
    for d in (0, 1, 2):
        budget = (factor+n+1)**d
        ok = shrink(budget, retained+2, limit+1) > 0
        assert ok == (amount <= budget)
        assert (amount if ok else 2) <= budget+2
        if d and q <= (w+6)**(d-1):
            assert ok
        stats['guards'] += 1
        stats['disabled'] += not ok
        stats['beyond component test'] += ok and (m+1)**(limit+1) > budget


def compare(n, edges, stats, exhaustive=True):
    graph = set(edges) | {(y, x) for x, y in edges}
    ns = [{y for x, y in graph if x == i} for i in range(n)]
    groups, _ = partition(n, edges)
    groups.append(())
    q = max(cover(ns, g) for g in groups)
    w = exact_width(n, graph)
    if exhaustive:
        assert min(move(ns, order, stats) for order in permutations(range(n))) == w
    else:
        assert move(ns, tuple(reversed(range(n))), stats) >= w
    assert w <= q
    for limit in range(n+1):
        leaves = omitted(ns, limit)
        b = max(len(set(g) - leaves) for g in groups)
        if limit >= w:
            assert q <= b and all(x not in leaves or y not in leaves for x, y in edges)
        assert b <= q + q*q*limit
    for t in range(w+1):
        limit = 5*(t+1)
        if w <= limit:
            leaves = omitted(ns, limit)
            b = max(len(set(g) - leaves) for g in groups)
            guard(n, max(map(len, groups)), q, w, t, b, stats)
    if n <= 4 or len(edges) == n-1 and q == 1:
        bank(ns, edges, groups, w, q, stats)
    stats['orders'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    totals = Counter()
    for n, edges in cases():
        if n > 5:
            break
        compare(n, edges, totals)
    # The vertex with all three neighbors has no twin but every pair
    # has four common neighbors. The reversed order eliminates it first.
    edges = tuple((x, 3+3*j+i) for j, pair in enumerate(combinations(range(3), 2))
                  for i in range(3) for x in pair) + tuple((x, 12) for x in range(3))
    unique = totals['unique multineighbor leaves']
    compare(13, edges, totals, exhaustive=False)
    assert totals['unique multineighbor leaves'] > unique
    # Just arithmetic for K_{w,N}, N above the cutoff, and t=w.
    for w in (1, 2, 5, 16, 31, 64):
        guard(w+2**(w+40), w+2**(w+40), w, w, w, w, totals)
    print('pair threshold', dict(sorted(totals.items())))
