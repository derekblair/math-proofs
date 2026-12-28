"""Check the weighted grid reduction from sorted cliques.

Read a common named tape in both modes. Count full selections by testing
acyclicity of contracted pairs, independently of the source graph search.
On tiny instances enumerate all feasible matchings, including negative arcs.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random

from jump_expression_search_replay import clean, interpret, subsets


def blocks(k):
    return k + k*k + k


def forward(k, a, b):
    end = k+k*k
    return ((a < k <= b < end and a == (b-k)//k) or
            (k <= a < end <= b and (a-k) % k == b-end))


def tape(k, size):
    """Colours 1..2m for old vertices, 2m+1..4m for the new value."""
    m = blocks(k)
    row = range(2*m)
    out = [(0, 0, 0)]
    for x in range(size):
        for i in row:
            name = 2*((i//2)*size+x) + i % 2
            out.extend([(1, 1+2*m+i, name), (2, 0, 0)])
        for a, b in product(range(m), repeat=2):
            i, j = 1+2*a, 2+2*b
            always = a == b or forward(k, a, b)
            if always:
                out.append((4, 2*m+i, 2*m+j))
            if always or forward(k, b, a):
                out.extend([(4, i, 2*m+j), (4, 2*m+i, j)])
        out.extend((3, 1+2*m+i, 1+i) for i in row)
    return out


def read(program, total, palette, directed):
    """Index the linear tape by colour to avoid scanning all vertex pairs."""
    buckets = [set() for _ in range(palette)]
    edges = set()
    assert program[0] == (0, 0, 0) and clean(program)
    leaf = None
    for op, i, j in program[1:]:
        assert 0 <= i < palette
        if op == 2:
            assert leaf is not None
            buckets[leaf[0]].add(leaf[1])
            leaf = None
            continue
        assert leaf is None
        if op == 1:
            assert 0 <= j < total
            leaf = (i, j)
        elif op == 3:
            assert 0 <= j < palette and i != j
            buckets[j].update(buckets[i])
            buckets[i].clear()
        else:
            assert op == 4 and 0 <= j < palette
            edges.update(product(buckets[i], buckets[j]))
            if not directed:
                edges.update(product(buckets[j], buckets[i]))
    colours = {v: i for i, bucket in enumerate(buckets) for v in bucket}
    assert leaf is None and len(colours) == total
    result = tuple(colours[v] for v in range(total)), edges
    if total <= 48:
        assert result == interpret(program, total, palette, directed)
    return result


@cache
def diagram(n, k):
    m = blocks(k)
    size = n+1
    total = 2*m*size
    # Build rectangles directly from coordinates, independently of forward().
    contacts = set()
    for i, j in product(range(k), repeat=2):
        cell = k+i*k+j
        contacts.update([(i, cell), (cell, k+k*k+j)])
    edges = {(2*(a*size+x), 2*(b*size+y)+1)
             for a, b in contacts | {(i, i) for i in range(m)}
             for x, y in product(range(size), repeat=2)}
    edges.update((2*(b*size+y), 2*(a*size+x)+1)
                 for a, b in contacts for x, y in product(range(size), repeat=2)
                 if x != y)
    assert len(edges) == (m+2*k*k)*size**2 + 2*k*k*size*(size-1)
    program = tape(k, size)
    final = tuple(1+2*(v//(2*size))+v % 2 for v in range(total))
    symmetric = edges | {(b, a) for a, b in edges}
    for directed, target in ((True, edges), (False, symmetric)):
        assert read(program, total, 4*m+1, directed) == (final, target)
    return frozenset(edges)


def positive(n, k, graph, padded):
    def good(a, x, y):
        if n in (x, y):
            return padded and x == y
        if a < k or a >= k+k*k:
            return x == y
        i, j = divmod(a-k, k)
        if i == j:
            return x == y
        return (x, y) in graph if i < j else (y, x) in graph

    return [[(2*(a*(n+1)+x), 2*(a*(n+1)+y)+1)
             for x, y in product(range(n+1), repeat=2) if good(a, x, y)]
            for a in range(blocks(k))]


def matrix_pairs(n, k, graph, padded):
    """Recompute paid pairs from the numbered input, including ignored loops."""
    rows = [[i == j or (j, i) in graph for j in range(n)] for i in range(n)]
    for a in range(blocks(k)):
        if a < k:
            i = j = a
        elif a < k+k*k:
            i, j = divmod(a-k, k)
        else:
            i = j = a-k-k*k
        for x, y in product(range(n+1), repeat=2):
            edge = (x < n and y < n and x != y and (rows[x][y] or rows[y][x]))
            same = i == j and x == y and x < n
            ordered = edge and ((i < j and x < y) or (j < i and y < x))
            if same or ordered or (padded and x == y == n):
                yield 2*(a*(n+1)+x), 2*(a*(n+1)+y)+1


def realize(total, edges, chosen):
    """Rows, cells and columns are contiguous in increasing block order."""
    used = {a for e in chosen for a in e}
    order = [a for a in range(0, total, 2) if a not in used]
    order.extend(a for e in sorted(chosen) for a in e)
    order.extend(a for a in range(1, total, 2) if a not in used)
    pos = {a: i for i, a in enumerate(order)}
    assert len(order) == len(pos) == total
    assert all(pos[a] < pos[b] for a, b in edges)
    assert edges.intersection(zip(order, order[1:])) == chosen


def feasible(edges, chosen):
    # Each unmatched lower vertex is a source, each unmatched upper a sink.
    # On contracted pairs repeatedly remove an arbitrary source.
    left = dict(chosen)
    assert len(left) == len(set(left.values())) == len(chosen)
    while left:
        for a, b in left.items():
            if all(x == a or (x, b) not in edges for x in left):
                del left[a]
                break
        else:
            return False
    return True


def full(k, edges, candidates, stats):
    # A complete rectangle allows at most one selected pair. Reaching the
    # threshold requires one positive pair from every block. Only prune a
    # partial choice when its contracted graph already contains a cycle.
    order = []
    for i in range(k):
        order.extend([i, k+i*k+i, k+k*k+i])
        for j in range(i):
            order.extend([k+i*k+j, k+j*k+i])
    assert sorted(order) == list(range(blocks(k)))
    found = set()

    def visit(chosen):
        if len(chosen) == len(order):
            found.add(frozenset(chosen))
            return
        for edge in candidates[order[len(chosen)]]:
            trial = chosen + [edge]
            stats['partial tests'] += 1
            if feasible(edges, trial):
                visit(trial)
            else:
                stats['cycle rejections'] += 1

    visit([])
    return found


@cache
def matchings(n, k):
    edges = diagram(n, k)
    by_source = {}
    for a, b in edges:
        by_source.setdefault(a, []).append(b)
    family = {frozenset()}
    for a, targets in by_source.items():
        family |= {s | {(a, b)} for s in family for b in targets
                   if b not in dict(s).values() and feasible(edges, [*s, (a, b)])}
    return family


def check(n, k, graph, stats):
    edges = diagram(n, k)
    size = n+1
    cliques = {c for c in combinations(range(n), k)
               if all(pair in graph for pair in combinations(c, 2))}
    stats['instances'] += 1
    stats['source cliques'] += len(cliques)
    stats['no clique'] += not cliques
    for padded in (False, True):
        candidates = positive(n, k, graph, padded)
        good = {e for row in candidates for e in row}
        assert good == set(matrix_pairs(n, k, graph, padded))
        assert good <= edges
        found = full(k, edges, candidates, stats)
        expected = cliques | ({(n,)*k} if padded else set())
        assert len(found) == len(expected)
        assert {tuple(v//2 % size for v, _ in sorted(s)[:k]) for s in found} == expected
        stats['padded full' if padded else 'unpadded full'] += len(found)
        if padded:
            skip = int(k > 0)
            assert len(found) - skip == len(cliques)
            assert (skip < len(found)) == bool(cliques)
        # At a tight score even a zero-price extra arc must be impossible.
        for chosen in found:
            realize(2*size*blocks(k), edges, chosen)
            starts, ends = set(dict(chosen)), set(dict(chosen).values())
            for a, b in edges:
                if a not in starts and b not in ends:
                    assert any((a, y) in edges and (x, b) in edges for x, y in chosen)
                    stats['extra pairs excluded'] += 1
        if 2*size*blocks(k) <= 18:
            family = matchings(n, k)
            signed = {s: 2*len(s & good)-len(s) for s in family}
            best = max(signed.values())
            assert best == max(len(s & good) for s in family) <= blocks(k)
            assert found == {s for s, value in signed.items() if value == blocks(k)}
            assert found == {s for s in family if len(s & good) == blocks(k)}
            assert (best == blocks(k)) == bool(expected)
            stats['matching comparisons'] += len(family)
            stats['optima checked'] += 1


def controls():
    # Removing the reverse links enables inconsistent choices, even when
    # the graph has fewer vertices than the requested clique.
    n, k = 2, 3
    candidates = positive(n, k, {(0, 1)}, False)
    edges = diagram(n, k)
    assert not full(k, edges, candidates, Counter())
    broken = {(a, b) for a, b in edges if a//(2*(n+1)) <= b//(2*(n+1))}
    assert len(full(k, broken, candidates, Counter())) == n**(3*k)
    # Mixing ordinary and sentinel values on diagonal cells breaks the count.
    n, k = 1, 1
    candidates = positive(n, k, set(), True)
    candidates[1].append((4, 7))
    assert len(full(k, diagram(n, k), candidates, Counter())) == 3


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    small = Counter()
    for n in range(5):
        for graph in subsets(combinations(range(n), 2)):
            for k in range(4):
                check(n, k, graph, small)
    print('exhaustive', dict(sorted(small.items())))
    large = Counter()
    rng = Random(76196)
    for n in (5, 6, 7):
        pairs = tuple(combinations(range(n), 2))
        for p in (0, .25, .5, .75, 1):
            graph = {e for e in pairs if rng.random() < p}
            for k in (2, 3, 4):
                check(n, k, graph, large)
    print('larger', dict(sorted(large.items())))
    controls()
    print('distinct tapes', diagram.cache_info().currsize, 'negative controls 2')
