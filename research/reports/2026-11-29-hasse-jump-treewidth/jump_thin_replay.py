"""Independent finite checks for the direct thin-set reduction and sweep."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, count, product
from random import Random

from jump_has_tw_eth_c6_replay import max_acyclic_matching, unweighted_c6_poset


def hits(q, sets):
    return any(all(any(col == word[r] for r, col in enumerate(row)) for row in sets)
               for word in product(range(q), repeat=q))


def instance(q, sets):
    """Number the rows, marks and local witnesses in that order."""
    base = 2*q + 1
    n = base + 2*q*len(sets)
    arcs = set(combinations(range(q, base), 2))
    intervals = [(0, len(sets), v) for v in range(base)]
    for c, row in enumerate(sets):
        for r, col in enumerate(row):
            left = base + 2*(q*c + r)
            j = r if col is None else col
            path = [q+j, left, r, left+1, q+j+1]
            arcs.update(zip(path, path[1:]))
            if col is None:
                arcs.update([(left, left+1), (left+1, left)])
            for b in range(2):
                intervals.append((c, c, base+2*r+b))
                for other in range(base + 2*q*c, left):
                    arcs.update([(left+b, other), (other, left+b)])
    assert len(intervals) == n and all(x != y for x, y in arcs)
    return sorted(arcs), intervals


def largest_dag(n, arcs):
    """Branch on the vertices of a directed cycle until none remains."""
    out = [[] for _ in range(n)]
    for x, y in arcs:
        out[x].append(y)

    def cycle(vertices):
        path = []
        active = {}
        seen = set()

        def visit(v):
            seen.add(v)
            active[v] = len(path)
            path.append(v)
            for w in out[v]:
                if w not in vertices:
                    continue
                if w in active:
                    return path[active[w]:]
                if w not in seen:
                    found = visit(w)
                    if found:
                        return found
            path.pop()
            del active[v]

        for x in vertices:
            if x not in seen:
                found = visit(x)
                if found:
                    return found

    @lru_cache(None)
    def solve(vertices):
        obstruction = cycle(vertices)
        if not obstruction:
            return vertices
        return max((solve(vertices - {x}) for x in obstruction), key=len)

    result = solve(frozenset(range(n)))
    solve.cache_clear()
    return result


def matching_by_peeling(adj):
    """Exact alternating-cycle-free matching via successive private columns.

    In any nonempty acyclic matching the first matched block in a
    topological order has an upper neighbour private to its lower vertex
    among the remaining lower endpoints. A row
    with a private column may always be matched first in this peeling,
    using that column. Otherwise at least one row must be discarded.
    """
    cols = [0]*len(adj)
    for i, row in enumerate(adj):
        for j in row:
            cols[j] |= 1 << i

    @lru_cache(None)
    def possible(rows, budget):
        while rows:
            forced = 0
            for mask in cols:
                live = mask & rows
                if live.bit_count() == 1:
                    forced |= live
            if not forced:
                if not budget:
                    return False
                return any(possible(rows ^ (1 << i), budget - 1)
                           for i in range(len(adj)) if rows & (1 << i))
            rows ^= forced
        return True

    for budget in count():
        if possible((1 << len(adj)) - 1, budget):
            possible.cache_clear()
            return len(adj) - budget


def lifted(arcs, intervals, keys):
    """Assign a distinct time within each source block to each arc."""
    span = len(arcs) + 1
    result = [(lo*span, (hi+1)*span-1, 2*key+b)
              for lo, hi, key in intervals for b in range(2)]
    for i, (x, y) in enumerate(arcs):
        time = max(intervals[x][0], intervals[y][0])*span + i
        result.extend((time, time, 2*keys+j) for j in range(4))
    return result


def check_path(arcs, intervals, keys):
    latest = [-1]*keys
    for lo, hi, key in sorted(intervals):
        assert 0 <= key < keys and latest[key] < lo <= hi
        latest[key] = hi
    for x, y in arcs:
        a, b, _ = intervals[x]
        c, d, _ = intervals[y]
        assert max(a, c) <= min(b, d)


def emit(edges, intervals, rng):
    """One paint and one singleton union per vertex, then all incident links."""
    times = [t[0] for t in intervals]
    keys = [t[2] for t in intervals]
    order = list(range(len(intervals)))
    rng.shuffle(order)
    order.sort(key=times.__getitem__)
    program = [('empty', None, None)]
    old = []
    for v in order:
        key = keys[v]
        program.extend([('paint', key, None), ('add', v, key)])
        program.extend(('link', key, keys[u]) for u in old if (v, u) in edges)
        program.extend(('link', keys[u], key) for u in old if (u, v) in edges)
        old.append(v)
    return program


def evaluate(program, symmetric, palette):
    """Execute links on *whole* colour classes without assuming singletons."""
    classes = defaultdict(set)
    edges, vertices = set(), set()
    reused = 0
    for op, x, y in program:
        if op == 'empty':
            assert not vertices
        elif op == 'paint':
            assert 0 <= x < palette-1 and y is None
            reused += bool(classes[x])
            classes[y].update(classes.pop(x))
        elif op == 'add':
            assert 0 <= y < palette-1 and x not in vertices
            vertices.add(x)
            classes[y].add(x)
        else:
            assert op == 'link' and x != y and x is not None and y is not None
            edges.update(product(classes[x], classes[y]))
            if symmetric:
                edges.update(product(classes[y], classes[x]))
    return vertices, edges, reused


def check(q, sets, rng, stats):
    yes = hits(q, sets)
    arcs, intervals = instance(q, sets)
    n = len(intervals)
    quota = 2*q + 1 + 2*len(sets)
    kept = largest_dag(n, arcs)
    best = len(kept)
    assert best <= quota and (best == quota) == yes
    word = list(range(q))
    for r in range(q):
        requested = []
        for c, row in enumerate(sets):
            left = 2*q + 1 + 2*(q*c + r)
            if {left, left+1} <= kept:
                requested.append(row[r])
        if requested:
            assert None not in requested
            word[r] = requested[0]
            if yes:
                assert len(set(requested)) == 1
                stats['repeated demands'] += len(requested) > 1
    assert all(any(col == word[r] for r, col in enumerate(row)) for row in sets) == yes
    keys = 4*q + 1
    check_path(arcs, intervals, keys)
    rng.shuffle(arcs)
    bags = lifted(arcs, intervals, keys)
    adj = unweighted_c6_poset(n, arcs)
    edges = {(2*x, 2*y+1) for x, ys in enumerate(adj) for y in ys}
    size = len(bags)
    assert size == 2*n + 4*len(arcs) and len(edges) == n + 6*len(arcs)
    check_path(edges, bags, 8*q+6)
    if n <= 11:
        optimum = matching_by_peeling(adj)
        if len(adj) <= 20:
            assert optimum == max_acyclic_matching(adj)
            stats['matching cross-checks'] += 1
        jumps = size - 1 - optimum
        assert optimum == best + 2*len(arcs)
        assert (jumps+1+quota == 2*n+2*len(arcs)) == yes
        stats['matching optima'] += 1
    for _ in range(2):
        program = emit(edges, bags, rng)
        length = len(program) + size  # add abbreviates leaf and fork
        assert length == 1 + 3*size + len(edges) <= (size+1)**2
        assert size + length + 1 <= 98*(q+len(sets)+1)**8
        for symmetric in (False, True):
            vs, actual, reused = evaluate(program, symmetric, 8*q+7)
            assert vs == set(range(size))
            expected = edges | {(y, x) for x, y in edges} if symmetric else edges
            assert actual == expected
        stats['reused colours'] += reused
        stats['instructions'] += length
        stats['expressions'] += 1
    stats['yes' if yes else 'no'] += 1
    stats['instances'] += 1
    stats['largest target'] = max(stats['largest target'], size)


def main():
    rng = Random(19628)
    stats = Counter()
    for q, limit in enumerate((3, 4, 3, 1)):
        rows = tuple(product((None, *range(q)), repeat=q))
        for m in range(limit+1):
            for sets in product(rows, repeat=m):
                check(q, sets, rng, stats)
    print(dict(stats))


if __name__ == '__main__':
    main()
