"""Peel the undirected support of the original covers and rebuild by leaf insertion.

Compare success with cycle detection, replay the same tape in both modes,
and test the least palette on success also after expanding order profiles.
"""

from collections import Counter
from itertools import permutations, product
from random import Random

from jump_assembly_replay import groups, least, target
from jump_band_replay import layered, sweep
from jump_expression_search_replay import clean, interpret
from jump_profiles_replay import covers, inflate, orders, quotient, rename, shortest
from jump_two_replay import allowed, assemble, induced, path, read


def forest(n, edges):
    """Independent cycle test by joining components along successive edges."""
    parent = list(range(n))

    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for a, b in edges:
        x, y = root(a), root(b)
        if x == y:
            return False
        parent[x] = y
    return True


def peel(n, edges):
    live = list(range(n))
    removed = []
    while live:
        for v in live:
            neighbours = [u for u in live if (u, v) in edges or (v, u) in edges]
            if len(neighbours) <= 1:
                u = neighbours[0] if neighbours else None
                removed.append((v, u, (u, v) in edges))
                live.remove(v)
                break
        else:
            break
    return removed, live


def rebuild(n, edges, stats):
    removed, core = peel(n, edges)
    assert (not core) == forest(n, edges)
    stats['peels'] += 1
    if core:
        assert all(sum((u, v) in edges or (v, u) in edges for u in core) >= 2 for v in core)
        stats['rejected'] += 1
        return None
    tape = [(0, 0, 0)]
    roots, live = set(), set()
    for v, u, forward in reversed(removed):
        assert v not in live
        live.add(v)
        if u is None:
            roots.add(v)
            tape.extend([(1, 1, v), (2, 0, 0)])
        else:
            assert u in live
            at, = [i for i, op in enumerate(tape) if op == (1, 1, u)]
            link = (4, 1, 2) if forward else (4, 2, 1)
            tape[at+1:at+1] = [(1, 1, v), (3, 1, 2), (2, 0, 0), link, (3, 2, 0)]
            stats['parent to leaf' if forward else 'leaf to parent'] += 1
        assert len(tape) == 1 + 5*len(live) - 3*len(roots)
        if n <= 5 or len(live) == n:
            # Only roots remain live in colour 1 at the top. Every
            # nonroot is still available at its original leaf below.
            labels = tuple(int(x in roots) if x in live else -1 for x in range(n))
            arcs = frozenset((x, y) for x, y in edges if x in live and y in live)
            for d in (False, True):
                assert interpret(tape, n, 3, d) == (labels, target(arcs, d))
                stats['insertion readings'] += 1
    assert len(roots) == n-len(edges)
    assert len(tape) <= 5*n+1
    assert all(i and j for op, i, j in tape if op == 4)
    assert clean(tape)
    for d in (False, True):
        read(tape, n, 3, d, target(edges, d))
    stats['rebuilt'] += 1
    return tape


def check(n, rel, stats):
    labels, roots, edges, reduced = quotient(n, rel, Counter())
    r = len(roots)
    direct = rebuild(n, edges, stats)
    local = rebuild(r, reduced, stats)
    stats['orders'] += 1
    stats['largest'] = max(n, stats['largest'])
    if local is None:
        assert direct is None
        return None
    stats['forests'] += direct is not None
    stats['rescued by quotient'] += direct is None
    full = inflate(labels, local)
    assert len(full) == len(local) + 2*(n-r) <= 5*n+1
    blocks = [(g, quotient(len(g), induced(g, rel), Counter())) for g in groups(n, edges)]
    peak = max((len(q[1]) for _, q in blocks), default=0)
    small = allowed(n, peak, 4, 0)
    if not small:
        assert path(n, edges) is not None
        band, tape, _ = sweep(r, reduced)
        fallback = band+2, inflate(labels, tape)
    result = []
    for d in (False, True):
        graph = target(edges, d)
        read(full, n, 3, d, graph)
        k, old = assemble(blocks, d) if small else fallback
        read(old, n, k, d, graph)
        answer = min(3, k)
        read(old if k <= 3 else full, n, answer, d, graph)
        if n <= 4:
            assert least(n, d, graph)[0] == answer
            stats['literal minima'] += 1
        elif n == 5:
            assert (shortest(n, 2, d, graph) is not None) == (answer <= 2)
            stats['literal two-colour tests'] += 1
        assert (answer == 1) == (not edges)
        stats['improved'] += k > answer
        stats['maximum old palette'] = max(k, stats['maximum old palette'])
        stats['expanded readings'] += 1
        result.append(answer)
    assert result[0] <= result[1]
    return tuple(result)


def controls(stats):
    pentagon = frozenset({(0, 1), (1, 2), (0, 2), (3, 2), (3, 4), (0, 4)})
    assert check(5, pentagon, stats) is None
    # Stripping a pendant edge and an isolated point still leaves a cycle.
    extra = pentagon | {(3, 5)}
    assert peel(7, covers(7, extra))[1] == list(range(5))
    assert check(7, extra, stats) is None
    assert check(3, layered(range(3)), stats) == (2, 3)
    assert check(4, layered([0, 1, 0, 1]), stats) == (2, 2)
    rng = Random(78196)
    for n in (6, 12, 24, 48, 96):
        # The first and second layers occur at opposite ends of the
        # numbering. The previous sweep needs n+1 colours on this input.
        assert check(n, layered([0, *range(2, n), 1]), stats) == (3, 3)
        for copies in (1, 2):
            ids = list(range(n))*copies
            rng.shuffle(ids)
            assert check(len(ids), layered(ids), stats) == (3, 3)
        for _ in range(4):
            # Acyclic orientation of a random forest, then transitive closure.
            edges = set()
            for v in range(1, n):
                if rng.randrange(5):
                    u = rng.randrange(v)
                    edges.add((u, v) if rng.randrange(2) else (v, u))
            rows = [{y for x, y in edges if x == v} for v in range(n)]
            for i, row in enumerate(rows):
                for other in rows:
                    if i in other:
                        other.update(row)
            rel = frozenset((i, j) for i, row in enumerate(rows) for j in row)
            assert covers(n, rel) == edges
            ids = list(range(n))
            rng.shuffle(ids)
            widths = check(n, rename(rel, ids), stats)
            assert widths is not None
            ids.extend(rng.choices(range(n), k=n//2))
            rng.shuffle(ids)
            blown = frozenset((i, j) for i, j in product(range(len(ids)), repeat=2)
                              if (ids[i], ids[j]) in rel)
            assert check(len(ids), blown, stats) == widths
    assert stats['maximum old palette'] >= 97


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    small = Counter()
    for size in range(6):
        for order in {rename(a, p) for a in orders(size) for p in permutations(range(size))}:
            check(size, order, small)
    assert small['orders'] == 4474
    assert small['rescued by quotient'] and small['improved'] and small['rejected']
    print('labelled', dict(sorted(small.items())))
    large = Counter()
    controls(large)
    print('controls', dict(sorted(large.items())))
