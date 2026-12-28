"""Local quotient searches, leaf restoration and the full list of final keys.

All labelled orders through four vertices use independent whole-order
searches as controls. Larger instances use searches on the local quotients
only. Count key occurrences by traversing the row factors, retaining only
a count for each pair of dimensions.
"""

from collections import Counter
from functools import cache
from itertools import permutations, product
from random import Random

from jump_expression_search_replay import assignments, clean, interpret
from jump_profiles_replay import covers, directed_rows, inflate, orders, quotient, rename, shortest


def groups(n, edges):
    reach = [{x} for x in range(n)]
    for x, y in edges:
        reach[x].add(y)
        reach[y].add(x)
    for k in range(n):
        for row in reach:
            if k in row:
                row.update(reach[k])
    labels = tuple(map(max, reach))
    result = [[j for j in range(n) if labels[j] == i] for i in range(n)]
    assert all(set(result[labels[x]]) == reach[x] for x in range(n))
    return result


@cache
def count_keys(r, k):
    cols = assignments(range(r), range(k+1))
    links = assignments(tuple(product(range(k), repeat=2)), (False, True))
    length = sum(1 for _ in product(cols, links))
    assert length == (k+1)**r * 2**(k*k)
    return length


def target(g, directed):
    return g if directed else g | frozenset((y, x) for x, y in g)


def least(n, directed, graph):
    for k in range(n+2):
        tape = shortest(n, k, directed, graph)
        if tape:
            return k, tape
    raise AssertionError('No tape at the upper endpoint')


def check(n, rel, stats, small):
    graph = covers(n, rel)
    blocks = groups(n, graph)
    assert groups(n, rel) == blocks
    stats['orders'] += 1
    stats['several components'] += sum(bool(xs) for xs in blocks) > 1
    stats['largest'] = max(stats['largest'], n)
    for directed in (False, True):
        programs, palettes, counts, powers, diversities = [], [], [], [], []
        for names in blocks:
            m = len(names)
            sub = frozenset((a, b) for a, x in enumerate(names)
                            for b, y in enumerate(names) if (x, y) in rel)
            labels, roots, g, h = quotient(m, sub, Counter())
            assert rename(g, names) == {(x, y) for x, y in graph if x in names}
            r = len(roots)
            k, short = least(r, directed, target(h, directed))
            local = inflate(labels, short)
            moved = tuple((op, i, names[j] if op == 1 else j) for op, i, j in local)
            colours, got = interpret(moved, n, k, directed)
            assert [x for x, c in enumerate(colours) if c >= 0] == names
            assert got == rename(target(g, directed), names)
            d = len({frozenset(j for j in range(m) if (i, j) in g or (j, i) in g)
                     for i in range(m)})
            assert d <= r <= 2*d and k <= r+1
            programs.append(moved)
            palettes.append(k)
            counts.append(count_keys(r, k))
            powers.append((k+1)**r)
            diversities.append(d)
            stats['empty indices'] += m == 0
            stats['nonempty indices'] += m != 0
            stats['local collapses'] += m > r
            stats['redirected names'] += sum(x != a for a, x in enumerate(names))
        k = max([1] + palettes)
        tape = sum(programs, ()) + ((0, 0, 0),) + ((2, 0, 0),)*n
        assert clean(tape) and len(tape) == sum(map(len, programs))+n+1
        colours, got = interpret(tape, n, k, directed)
        assert -1 not in colours and got == target(graph, directed)
        if small:
            expected, direct = least(n, directed, target(graph, directed))
            assert k == expected and len(direct) <= len(tape)
            stats['whole-order checks'] += 1
        peak = max([2] + counts)
        demand = max(powers, default=0)
        D = max(diversities, default=0)
        L = min(n, 2*D)
        assert all(len(program) <= (L+3)*len(xs)+1
                   for program, xs in zip(programs, blocks, strict=True))
        assert len(tape) <= (L+5)*n+1
        assert demand <= sum(counts)
        assert 2**(k*k) <= peak <= 2 + demand * 2**(k*k)
        assert peak <= (2*D+2)**(2*D) * 2**((2*D+1)**2)
        global_profiles = len(set(directed_rows(n, rel)))
        assert peak <= (k+1)**global_profiles * 2**(k*k)
        stats['reduced exponent'] += demand < (k+1)**global_profiles and n > 0
        stats['key occurrences'] += sum(counts)
        stats['instructions'] += len(tape)
        stats['tapes'] += 1


def enlarged(rng, stats):
    # Interleaved components, repeated profiles in different directions,
    # missing indices and isolated vertices all occur.
    for _ in range(40):
        offset, rel = 0, set()
        for _ in range(rng.randint(2, 10)):
            q = rng.randint(1, 4)
            order = rng.choice(list(orders(q)))
            ids = [i for i in range(q) for _ in range(rng.randint(1, 6))]
            rel.update((offset+x, offset+y) for x, y in product(range(len(ids)), repeat=2)
                       if (ids[x], ids[y]) in order)
            offset += len(ids)
        perm = list(range(offset))
        rng.shuffle(perm)
        check(offset, rename(rel, perm), stats, False)
    for m in (8, 16, 32, 64, 128):
        # A growing matching has 2m global profiles and two per component.
        edges = frozenset((i, i+m) for i in range(m))
        assert len(set(directed_rows(2*m, edges))) == 2*m
        check(2*m, edges, stats, False)


def chains():
    # The long chains use the explicit witness. Only the short ones run
    # discovery. Never build the exponential directories for this family.
    for n in (*range(17), 32, 64, 128):
        tape = [(0, 0, 0)]
        for x in range(n):
            tape.extend([(1, 2, x), (2, 0, 0), (4, 1, 2), (3, 1, 0), (3, 2, 1)])
        edges = frozenset((x, x+1) for x in range(n-1))
        assert len(tape) == 5*n + 1
        assert len(set(directed_rows(n, frozenset((x, y) for x, y in
                   product(range(n), repeat=2) if x < y)))) == n
        if n:
            assert groups(n, edges)[-1] == list(range(n))
        for directed in (False, True):
            colours, got = interpret(tape, n, 3, directed)
            assert got == target(edges, directed)
            assert colours == (0,)*(n-1) + (1,)*bool(n)
            if n <= 4:
                k, _ = least(n, directed, frozenset(got))
                assert 1 <= k <= 3
                if n:
                    assert 2**n <= (k+1)**n <= count_keys(n, k)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    small = Counter()
    for n in range(5):
        for rel in {rename(r, p) for r in orders(n) for p in permutations(range(n))}:
            check(n, rel, small, True)
    assert small['orders'] == 243 and small['whole-order checks'] == 486
    print('labelled', dict(sorted(small.items())))
    large = Counter()
    enlarged(Random(74196), large)
    assert large['orders'] == 45 and large['several components'] == 45
    print('larger', dict(sorted(large.items())))
    chains()
    print('20 chains through 128 vertices, both modes')
    print('enumerated dimension pairs', count_keys.cache_info().misses)
