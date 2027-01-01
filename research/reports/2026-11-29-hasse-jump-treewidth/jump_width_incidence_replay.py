"""Width decisions on height-two orders, including negative trials.

The oracle uses bit-mask elimination and sees only the incidence graph.
We compare with direct permutation minima on the original graphs.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from jump_width_completion_replay import complete, exact_width, extract, measure


def incidence(n, relation):
    rows = [0] * (n + n*n)
    for i, j in product(range(n), repeat=2):
        point = n + i*n + j
        rows[point] = 1 << i
        rows[i] |= 1 << point
        if (i, j) in relation:
            rows[point] |= 1 << j
            rows[j] |= 1 << point
    # The only strict comparisons go from the lower part to the upper.
    assert all(x >> n == 0 for x in rows[n:])
    assert all(x & ((1 << n)-1) == 0 for x in rows[:n])
    return tuple(rows)


def width(graph):
    @cache
    def search(rows):
        options = sorted((ns.bit_count(), i) for i, ns in enumerate(rows) if ns)
        if not options:
            return 0
        best = len(rows)
        for degree, i in options:
            if degree >= best:
                break
            bits = ns = rows[i]
            child = list(rows)
            child[i] = 0
            while bits:
                j = (bits & -bits).bit_length() - 1
                child[j] = (rows[j] | ns) & ~((1 << i) | (1 << j))
                bits &= bits-1
            best = min(best, max(degree, search(tuple(child))))
            # Degree one deletes a leaf. At degree two the filled
            # remainder is a contraction, and a cycle forces width two.
            # There are no leaves left when the minimum degree is two.
            if degree <= 2:
                break
        return best

    answer = search(graph)
    search.cache_clear()
    return answer


@cache
def direct(n, simple):
    return exact_width(n, simple)


def raw():
    stats = Counter()
    for n in range(5):
        cells = tuple(product(range(n), repeat=2))
        for bits in range(1 << len(cells)):
            rel = {a for i, a in enumerate(cells) if bits >> i & 1}
            simple = frozenset((min(i, j), max(i, j)) for i, j in rel if i != j)
            w = direct(n, simple)
            v = width(incidence(n, rel))
            assert w <= v <= max(2, w)
            stats['matrices'] += 1
            stats['loops'] += any(x == y for x, y in rel)
            stats['strict increases at zero'] += w == 0 and w < v
            stats['strict increases at one'] += w == 1 and w < v
    assert stats['matrices'] == 66067
    assert stats['strict increases at zero'] and stats['strict increases at one']
    print('all Boolean relations through four vertices', dict(stats))


def run(n, edges, stats):
    w = direct(n, edges)
    if w < 2:
        stats['local cases'] += 1
        return
    calls = []
    transcript = []

    def matrix(current):
        both = current | {(y, x) for x, y in current} | {(x, x) for x in range(n)}
        return incidence(n, both)

    def oracle(vertices, current, k):
        if k < 2:
            return False
        assert vertices == frozenset(range(n))
        order = matrix(current)
        v = width(order)
        transcript.append(((k, order), v <= k))
        calls.append((k, v))
        assert len(order) == n+n*n and k <= w and v <= w+1
        assert v == direct(n, current)
        return v <= k

    missing = [e for e in combinations(range(n), 2) if e not in edges]
    k, filled, _ = complete(frozenset(range(n)), edges, missing, oracle)
    assert k == w and len(calls) == w-1+len(missing)
    tape = extract(range(n), edges, filled)
    assert measure(n, edges, tape) == w
    assert len(dict(transcript)) == len(transcript)
    assert [q for q, _ in transcript[:w-1]] == [(j, matrix(edges)) for j in range(2, w+1)]
    seen = []

    def recorded(vertices, current, k):
        if k < 2:
            return False
        assert vertices == frozenset(range(n))
        q = (k, matrix(current))
        old, reply = transcript[len(seen)]
        assert q == old
        seen.append(q)
        return reply

    again, result, _ = complete(frozenset(range(n)), edges, missing, recorded)
    assert len(seen) == len(transcript) and again == k and result == filled
    assert extract(range(n), edges, result) == tape
    stats['transcripts'] += 1
    stats['tapes'] += 1
    stats['calls'] += len(calls)
    stats['threshold failures'] += w-2
    stats['width plus one'] += sum(v > w for _, v in calls)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    raw()
    stats = Counter()
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        for m in range(len(pairs) + 1):
            for edges in combinations(pairs, m):
                run(n, frozenset(edges), stats)
    assert stats['local cases'] + stats['tapes'] == 1100
    assert stats['width plus one'] and stats['threshold failures']
    print('all simple graphs through five vertices', dict(stats))
