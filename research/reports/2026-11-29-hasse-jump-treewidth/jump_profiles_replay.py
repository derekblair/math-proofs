"""Finite controls for collapsing order profiles and expanding named tapes.

On up to four vertices compare shortest witnesses from inverse pending
pairs against independent closure on coloured graphs. The larger tests
use that closure only on the quotient. Profiles are also checked on all
naturally numbered strict orders through six vertices.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from random import Random

from jump_expression_search_replay import clean, concrete, interpret, predecessors


def orders(n):
    pairs = tuple(combinations(range(n), 2))
    for mask in product((False, True), repeat=len(pairs)):
        rel = frozenset(pair for pair, yes in zip(pairs, mask) if yes)
        if all((x, z) in rel for x, y in rel for w, z in rel if y == w):
            yield rel


def rename(rel, p):
    return frozenset((p[x], p[y]) for x, y in rel)


def covers(n, rel):
    return frozenset((x, y) for x, y in rel
                     if not any((x, j) in rel and (j, y) in rel for j in range(n)))


def directed_rows(n, rel):
    return [(tuple((x, j) in rel for j in range(n)), tuple((j, x) in rel for j in range(n)))
            for x in range(n)]


def quotient(n, rel, stats):
    profiles = directed_rows(n, rel)
    leaders = [profiles.index(row) for row in profiles]
    roots = [x for x in range(n) if leaders[x] == x]
    labels = tuple(roots.index(x) for x in leaders)
    m = len(roots)
    reduced = frozenset((i, j) for i, x in enumerate(roots) for j, y in enumerate(roots)
                        if (x, y) in rel)
    g, h = covers(n, rel), covers(m, reduced)
    assert [labels[x] for x in roots] == list(range(m))
    assert len(set(directed_rows(m, reduced))) == m
    rows = directed_rows(n, g)
    for x, y in product(range(n), repeat=2):
        assert (labels[x] == labels[y]) == (rows[x] == rows[y])
        assert ((x, y) in g) == ((labels[x], labels[y]) in h)
        assert ((x, y) in rel) == ((labels[x], labels[y]) in reduced)
    # Compare with the coarser partition by undirected open neighbourhood.
    groups = defaultdict(set)
    for x in range(n):
        neighbors = frozenset(y for y in range(n) if (x, y) in g or (y, x) in g)
        groups[neighbors].add(labels[x])
    assert m == sum(map(len, groups.values())) <= 2*len(groups)
    assert all(len(group) <= 2 for group in groups.values())
    stats['orders'] += 1
    stats['compressed'] += m < n
    stats['splits'] += m-len(groups)
    stats['largest'] = max(n, stats['largest'])
    return labels, roots, g, h


def scatter(i, names):
    if not names:
        return ((0, i, 0),)
    return tuple((1, i, x) for x in names) + ((2, 0, 0),)*(len(names)-1)


def inflate(labels, tape):
    result = ()
    for op, i, j in tape:
        if op == 1:
            result += scatter(i, [x for x, label in enumerate(labels) if label == j])
        else:
            result += ((op, i, j),)
    return result


def trim(roots, tape):
    if not roots:
        return ((0, 0, 0),)
    stack = []
    for op, i, j in tape:
        if op == 0:
            stack.append(())
        elif op == 1:
            stack.append(((1, i, roots.index(j)),) if j in roots else ())
        elif op == 2:
            right, left = stack.pop(), stack.pop()
            stack.append(left + right + (((2, 0, 0),) if left and right else ()))
        elif stack[-1]:
            stack[-1] += ((op, i, j),)
    result, = stack
    return result


@cache
def oracle(n, k, directed, graph):
    out = concrete(n, k, directed, allowed=graph)
    return min((gs[graph] for c, gs in out.items() if -1 not in c and graph in gs),
               default=None)


def witness(n, k, directed, graph):
    """Inverse search, suppressing colour permutations and vacuous links."""
    if not k:
        return None
    if not n:
        return ((0, 0, 0),)

    @cache
    def solve(c, f):
        s = frozenset(x for x in range(n) if c[x] >= 0)
        used = set(c)-{-1}
        target = frozenset((x, y) for x, y in graph if x in s and y in s)
        if any((c[x], c[y]) in f and (x, y) not in target for x in s for y in s):
            return None
        if len(s) == 1:
            x, = s
            return ((1, c[x], x),)
        best = None
        for children, op in predecessors(c, f, s, target, k, directed):
            if op[0] == 3 and len(set(children[0][0])-{-1}) <= len(used):
                continue
            if op[0] == 4 and not set(op[1:]) <= used:
                continue
            tape = ()
            for child, future in children:
                active = set(child)-{-1}
                block = solve(child, frozenset((i, j) for i, j in future
                                               if i in active and j in active))
                if not block:
                    break
                tape += block
            else:
                tape += (op,)
                if best is None or len(tape) < len(best):
                    best = tape
        return best

    live = (solve(c, frozenset()) for c in product(range(k), repeat=n)
            if tuple(dict.fromkeys(c)) == tuple(range(len(set(c)))))
    result = min(filter(None, live), key=len, default=None)
    solve.cache_clear()
    return result


@cache
def canonical(n, k, directed, graph):
    tape = witness(n, k, directed, graph)
    assert (len(tape) if tape else None) == oracle(n, k, directed, graph)
    return tape


def shortest(n, k, directed, graph):
    # Share the two independent searches only across renamings of one graph.
    edges, p = min((tuple(sorted(rename(graph, p))), p) for p in permutations(range(n)))
    tape = canonical(n, k, directed, frozenset(edges))
    if not tape:
        return None
    result = tuple((op, i, p.index(j) if op == 1 else j) for op, i, j in tape)
    assert clean(result)
    colors, got = interpret(result, n, k, directed)
    assert -1 not in colors and got == graph
    return result


def check(n, rel, stats, small):
    labels, roots, g, h = quotient(n, rel, stats)
    m = len(roots)
    for directed in (False, True):
        a, b = g, h
        if not directed:
            a = a | frozenset((y, x) for x, y in a)
            b = b | frozenset((y, x) for x, y in b)
        accepted = []
        for k in range((n if small else m)+2):
            stats['palette tests'] += 1
            reduced = shortest(m, k, directed, b)
            if small:
                direct = shortest(n, k, directed, a)
                assert bool(direct) == bool(reduced)
                stats['direct comparisons'] += 1
            if not reduced:
                assert not accepted
                continue
            accepted.append(k)
            full = inflate(labels, reduced)
            assert clean(full) and trim(roots, full) == reduced
            expected, _ = interpret(reduced, m, k, directed)
            colors, got = interpret(full, n, k, directed)
            assert got == a and colors == tuple(expected[x] for x in labels)
            assert len(full)+2*m == len(reduced)+2*n
            assert len(full) <= n*n+3*n+1
            stats['inflated tapes'] += 1
            stats['extra nodes'] += len(full)-len(reduced)
            if small:
                assert len(full) == len(direct)
                other = trim(roots, direct)
                colors, got = interpret(other, m, k, directed)
                assert got == b and -1 not in colors
                assert len(other) == len(reduced)
                stats['reverse trims'] += 1
        assert accepted and 1 <= min(accepted) <= m+1
        stats[f'least {min(accepted)}'] += 1


def enlarged(stats):
    rng = Random(318)
    for base in [1, 2, 3, 4]:
        for rel in orders(base):
            ids = [i for i in range(base) for _ in range(rng.randrange(2, 17))]
            rng.shuffle(ids)
            order = frozenset((x, y) for x, i in enumerate(ids) for y, j in enumerate(ids)
                              if (i, j) in rel)
            check(len(ids), order, stats, False)
    for n, layers in [(100, 1), (101, 2), (102, 3), (103, 4)]:
        order = frozenset((x, y) for x, y in product(range(n), repeat=2)
                          if x % layers < y % layers)
        check(n, order, stats, False)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    assert scatter(2, []) == ((0, 2, 0),)
    assert scatter(1, [4, 5, 9]) == ((1, 1, 4), (1, 1, 5), (1, 1, 9),
                                     (2, 0, 0), (2, 0, 0))
    checks = Counter()
    for size in range(7):
        for relation in orders(size):
            quotient(size, relation, checks)
    print('natural', dict(sorted(checks.items())))
    tests = Counter()
    for size in range(5):
        all_orders = {rename(rel, p) for rel in orders(size) for p in permutations(range(size))}
        for relation in all_orders:
            check(size, relation, tests, True)
    assert tests['orders'] == 243 and tests['compressed'] and tests['splits']
    print('labelled', dict(sorted(tests.items())))
    large = Counter()
    enlarged(large)
    assert large['compressed'] == large['orders']
    print('larger', dict(sorted(large.items())))
    print('independent oracle searches', oracle.cache_info().misses)
