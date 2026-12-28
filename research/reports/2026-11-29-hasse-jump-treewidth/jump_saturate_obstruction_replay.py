"""Check the common certificate guard and the pentagon with a growing tail.

For this family a three-colour tape and an induced path pin down the
palette. Compute directory lengths by arithmetic, without generating
the exponentially many rows. Check the compiler allowance separately.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product

from jump_assembly_replay import groups, least, target
from jump_band_replay import sweep
from jump_forest_palette_replay import forest, peel
from jump_profiles_replay import covers, orders, quotient, rename, shortest
from jump_saturate_assembly_replay import search
from jump_two_replay import allowed, ceiling, induced, read


def bulk(k):
    return (k+1)**(k-1)


def allowance(m):
    return (2*m+1)**(2*m)*2**(2*m) + (4*m+1)**(4*m)


def arithmetic():
    checks = 0
    for k in range(1, 129):
        for j in range(3):
            m = 4*k+j
            assert 4*m+2 <= (k+1)**6 and 6*(4*m) <= 144*k
            assert allowance(m) <= 2*((k+1)**k)**144
            checks += 1
    return checks


@cache
def widths(r, arcs):
    if r <= 4:
        return tuple(least(r, d, target(arcs, d))[0] for d in (False, True))
    # Cache only under vertex renaming for the five-vertex trials.
    key = min(tuple(sorted(rename(arcs, p))) for p in permutations(range(r)))
    return five(frozenset(key))


@cache
def five(arcs):
    return tuple(search(5, target(arcs, d), d)[0] for d in (False, True))


def guard(n, edges, largest, palettes, stats):
    band = max((abs(x-y) for x, y in edges), default=0)
    small = allowed(n, largest, 4, 0)
    eligible = forest(n, edges)
    assert eligible == (not peel(n, edges)[1])
    assert band > 1 or eligible
    ready = []
    for k in palettes:
        old = k if small else band+2
        ready.append(small or old <= 3 or eligible)
        if ready[-1]:
            assert bulk(k) <= ceiling(4)+16
    assert ready[0] == ready[1] == (small or eligible)
    stats['guard pairs'] += 1
    stats['rejected pairs'] += not ready[0]
    return ready


@cache
def count(r, k):
    assert r <= 5
    return sum(1 for _ in product(range(k+1), repeat=r))


def compare(n, rel, stats):
    _, roots, edges, reduced = quotient(n, rel, Counter())
    peak, residual, length, widths_max = [0, 0], [0, 0], [0, 0], [1, 1]
    largest = 0
    for names in groups(n, edges):
        _, reps, _, arcs = quotient(len(names), induced(names, rel), Counter())
        r = len(reps)
        largest = max(largest, r)
        ks = widths(r, arcs)
        assert ks[0] <= ks[1] <= 4*ks[0]
        ready = guard(r, arcs, r, ks, stats)
        for d, k in enumerate(ks):
            request = 0 if ready[d] else r
            rows = count(request, k)
            assert rows == (k+1)**request
            assert bulk(k) <= (k+1)**r
            widths_max[d] = max(widths_max[d], k)
            residual[d] = max(residual[d], request)
            peak[d] = max(peak[d], rows)
            length[d] += rows
    guard(len(roots), reduced, largest, widths_max, stats)
    assert residual[0] == residual[1]
    assert peak[0] <= peak[1] <= peak[0]**3
    for d, k in enumerate(widths_max):
        if n <= 4:
            assert least(n, bool(d), target(edges, bool(d)))[0] == k
            stats['direct minima'] += 1
        assert peak[d] <= length[d] <= n*peak[d]
        assert bulk(k) <= peak[d]+ceiling(4)+16
    stats['orders'] += 1
    stats['unequal palettes'] += widths_max[0] != widths_max[1]
    stats['nonzero residual'] += residual[0] > 0


def witness(n):
    # Make 0->1 and 2->3 separately. Join 0->2, then give 1 and 3
    # their common successor 4. At the end only 4 has colour one.
    tape = [(1, 2, 0), (1, 0, 1), (2, 0, 0), (4, 2, 0),
            (1, 1, 2), (1, 0, 3), (2, 0, 0), (4, 1, 0),
            (2, 0, 0), (4, 2, 1), (3, 1, 2), (1, 1, 4),
            (2, 0, 0), (4, 0, 1), (3, 2, 0)]
    for v in range(5, n):
        tape.extend([(1, 2, v), (2, 0, 0), (4, 1, 2), (3, 1, 0), (3, 2, 1)])
    assert len(tape) == 15 + 5*(n-5)
    return tape


def tail(n, stats):
    size = n+5
    rel = frozenset(combinations(range(size), 2)) - {(1, 2), (1, 3)}
    labels, roots, edges, reduced = quotient(size, rel, Counter())
    assert labels == tuple(range(size)) and roots == list(range(size))
    assert edges == reduced == {(0, 1), (0, 2), (1, 4)} | {
        (i, i+1) for i in range(2, size-1)}
    assert groups(size, edges) == [[]]*(size-1) + [list(range(size))]
    assert peel(size, edges)[1] == list(range(5))
    assert guard(size, reduced, size, (3, 3), stats) == [False, False]
    spread, tape, _ = sweep(size, reduced)
    assert spread == 3
    for d in (False, True):
        graph = target(edges, d)
        read(tape, size, 5, d, graph)
        read(witness(size), size, 3, d, graph)
        path = induced([0, 2, 3, 4], graph)
        assert path == target(frozenset({(0, 1), (1, 2), (2, 3)}), d)
        assert shortest(4, 2, d, path) is None
        if size == 5:
            assert least(size, d, graph)[0] == 3
            stats['direct minima'] += 1
        if size <= 6:
            assert search(size, graph, d)[0] == 3
            stats['saturated minima'] += 1
        # One full request and one empty colouring per unused index.
        peak = (3+1)**len(roots)
        directory = peak + size-1
        assert 3**n <= 4**(n+5) == peak <= directory
        assert bulk(3) <= peak + ceiling(4)+16
        stats['readings'] += 1
    stats['tails'] += 1
    stats['largest'] = max(stats['largest'], size)


def growth():
    # For each trial polynomial find a threshold. Once m+1 >= e,
    # ((m+2)/(m+1))^e decreases, so the checked one-step inequality
    # persists and the directory lower bound stays ahead thereafter.
    checks = 0
    for c, e in product((0, 1, 17, 2**128), (0, 1, 3, 16, 64)):
        m = max(5, e)
        while 4**m <= c*(m+1)**e:
            m *= 2
        assert (m+2)**e < 4*(m+1)**e
        assert 4**m > c*(m+1)**e
        checks += 1
    return checks


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    small = Counter()
    for size in range(6):
        for rel in {rename(a, p) for a in orders(size) for p in permutations(range(size))}:
            compare(size, rel, small)
    assert small['orders'] == 4474 and small['direct minima'] == 486
    assert small['nonzero residual'] and small['unequal palettes']
    print('labelled', dict(sorted(small.items())))
    cases = Counter()
    for extra in (*range(13), 27, 59, 95, 123):
        tail(extra, cases)
    print('pentagon', dict(sorted(cases.items())))
    print('compiler bounds', arithmetic(), 'growth thresholds', growth())
