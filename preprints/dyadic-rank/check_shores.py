"""Bounded comparisons for MomentTag and MomentShore. Run with python3 -B.

Use exact integer elimination over the rationals. For the small hosts, emit
every slate, including impossible ones. Check instruction counts against a
separate recurrence, then differentiate the actual sum and product program.
For larger examples skip overfull shores, restrict a role to outgoing colors
attained by an eligible vertex on its shore, and drop a product if any child
domain is empty. The pruning never tests a weight. Only the full programs
check emitted sizes. All examples check the envelope on the unpruned shape.
"""
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import comb, prod
from random import Random


def pivots(rows, columns):
    """Preserve rational rank by eliminating below each nonzero pivot."""
    matrix = [[int(a in row) for a in columns] for row in rows]
    selected = set()
    for j, a in enumerate(columns):
        k = len(selected)
        pivot = next((i for i in range(k, len(matrix)) if matrix[i][j]), None)
        if pivot is None:
            continue
        selected.add(a)
        matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
        for i in range(k+1, len(matrix)):
            p, q = matrix[k][j], matrix[i][j]
            if q:
                matrix[i] = [p*x-q*y for x, y in zip(matrix[i], matrix[k], strict=True)]
    return selected


def rank(rows, columns):
    ids = pivots(rows, columns)
    signatures = {row.intersection(columns) for row in rows}
    tags = {signature.intersection(ids) for signature in signatures}
    assert len(signatures) == len(tags) <= 2**len(ids)
    return len(ids)


def rectangles():
    """All binary rectangles with each dimension between zero and four."""
    counts = Counter()
    for m, n in product(range(5), repeat=2):
        subsets = [frozenset(j for j in range(n) if key >> j & 1) for key in range(1 << n)]
        for rows in product(subsets, repeat=m):
            r = rank(rows, range(n))
            transpose = [frozenset(i for i, row in enumerate(rows) if j in row) for j in range(n)]
            assert len(pivots(transpose, range(m))) == r
            counts[r] += 1
    # This cut has determinant -2. Binary field rank would be too small.
    assert rank(tuple(map(frozenset, [(0, 1), (0, 2), (1, 2)])), range(3)) == 3
    return counts


def literal(graph, order, edges, masks, weights):
    n, k = len(graph), len(weights)
    total, profile = 0, [0]*(k*n)
    for f in permutations(order, k):
        if all(x in masks[i] for i, x in enumerate(f)) and all(f[j] in graph[f[i]] for i, j in edges):
            term = prod(weights[i][x] for i, x in enumerate(f))
            total += term
            for i, x in enumerate(f):
                profile[i*n+x] += term
    return total, profile


def sweep(code, weights):
    """One forward and reverse sweep, with no division at zero inputs."""
    inputs = [w for row in weights for w in row]
    values = inputs.copy()
    for op, i, j in code:
        if op == 'lit':
            values.append(i)
        else:
            values.append(values[i]*values[j] if op == 'mul' else values[i]+values[j])
    adj = [0]*len(values)
    adj[-1] = 1
    for k in reversed(range(len(code))):
        op, i, j = code[k]
        a = adj[k+len(inputs)]
        if op == 'mul':
            adj[i] += a*values[j]
            adj[j] += a*values[i]
        elif op == 'add':
            adj[i] += a
            adj[j] += a
    return values[-1], [v*adj[i] for i, v in enumerate(inputs)]


def check(graph, order, edges, masks, weights, stats, full=False):
    n, k = len(graph), len(weights)
    depth = (n-1).bit_length() if n else 0
    rows = tuple(map(frozenset, graph))
    expected = literal(graph, order, edges, masks, weights)
    for i in range(k):
        assert sum(expected[1][i*n:(i+1)*n]) == expected[0]

    @cache
    def cut(vs):
        s, t = vs[:len(vs)//2], vs[len(vs)//2:]
        colors = ({frozenset()} | {rows[x].intersection(t) for x in s}
                  | {rows[y].intersection(s) for y in t})
        r = max(rank([rows[x] for x in s], t), rank([rows[y] for y in t], s))
        assert len(colors) <= 1 + 2*2**r
        return s, t, colors, r

    @cache
    def shape(vs, d, a):
        """Count the full tree with all tip options rejected or accepted."""
        if not a or not d:
            return (3, 6) if a == 1 else (1, 1)
        s, t, colors, _ = cut(vs)
        sizes = [1, 1]  # Outer accumulator.
        for b in range(a+1):
            count = len(colors)**a if 0 < b < a else 1
            left, right = shape(s, d-1, b), shape(t, d-1, a-b)
            for i in range(2):
                # Inner zero and outer add, then a product and add per slate.
                sizes[i] += comb(a, b)*(2+count*(2+left[i]+right[i]))
        return tuple(sizes)

    def bound(vs, d):
        if not d:
            return 0
        s, t, _, r = cut(vs)
        return max(r, bound(s, d-1), bound(t, d-1))

    r = bound(order, depth)
    fan = (2*2**r+1)**k
    rate = 11+2**k*(4*fan+2)
    low, high = shape(order, depth, k)
    assert high <= 2**depth*(rate*(depth+1))**k

    def compile_tree(prune):
        code, accepted = [], 0

        def emit(op, i, j=None):
            code.append((op, i, j))
            return n*k+len(code)-1

        def visit(vs, d, domains):
            nonlocal accepted
            roles = tuple(domains)
            if not roles:
                return emit('lit', 1)
            if not d:
                if len(roles) != 1:
                    return emit('lit', 0)
                i, = roles
                outer, inner = emit('lit', 0), emit('lit', 0)
                for x in vs:
                    if x in domains[i] and ((i, i) not in edges or x in rows[x]):
                        accepted += 1
                        leaf = emit('mul', emit('lit', 1), i*n+x)
                        inner = emit('add', inner, leaf)
                return emit('add', outer, inner)

            s, t, colors, _ = cut(vs)
            outer = emit('lit', 0)
            for sides in product((0, 1), repeat=len(roles)):
                b = tuple(i for i, side in zip(roles, sides, strict=True) if not side)
                c = tuple(i for i in roles if i not in b)
                if prune and (len(b) > len(s) or len(c) > len(t)):
                    continue
                # Each inactive role is blank. A one-sided split has one slate.
                choices = {}
                sites = {}
                for own, other, here, there in ((b, c, s, t), (c, b, t, s)):
                    for i in own:
                        sites[i] = {x: rows[x].intersection(there) if other else frozenset()
                                    for x in here if x in domains[i]}
                        choices[i] = (set(sites[i].values()) if prune
                                      else colors if other else {frozenset()})
                inner = emit('lit', 0)
                for slate in product(*(choices[i] for i in roles)):
                    u = dict(zip(roles, slate, strict=True))

                    def child(own, other):
                        return {i: {x for x, tint in sites[i].items() if tint == u[i]
                                    and all(x in u[j] for j in other if (j, i) in edges)}
                                for i in own}

                    left, right = child(b, c), child(c, b)
                    if prune and (not all(left.values()) or not all(right.values())):
                        continue
                    xy = emit('mul', visit(s, d-1, left), visit(t, d-1, right))
                    inner = emit('add', inner, xy)
                outer = emit('add', outer, inner)
            return outer

        root = visit(order, depth, dict(enumerate(masks)))
        assert root == n*k+len(code)-1
        if not prune:
            assert len(code) == low+3*accepted <= high
            stats.update(full=1, instructions=len(code))
        assert sweep(code, weights) == expected
        code.clear()

    if full:
        compile_tree(False)
    compile_tree(True)
    stats.update(cases=1, entries=n*k, sums=k, nonzero=sum(v != 0 for v in expected[1]))
    return r, expected[0]


def paths(p):
    return {(0, i) for i in range(2, p+2)} | {(i, 1) for i in range(2, p+2)}


def small():
    """Every loopless directed support through order three, then three specific cases."""
    stats = Counter()
    for n in range(4):
        order = tuple(reversed(range(n)))
        arcs = [(i, j) for i in order for j in order if i != j]
        for key in range(1 << len(arcs)):
            graph = [[] for _ in order]
            for bit, (i, j) in enumerate(arcs):
                if key >> bit & 1:
                    graph[i].extend([j]*(1+bit % 2))
            for p in (0, 1):
                weights = [[(1, -2, 3, 0)[(x+2*i+key) % 4] for x in range(n)] for i in range(p+2)]
                check(graph, order, paths(p), [set(order)]*(p+2), weights, stats, full=True)
    # Explicit masks, self arcs, an empty role set and spare recursion depth.
    graph = [[0, 1, 2], [0, 2], [0, 1, 2]]
    check(graph, (1, 0, 2), {(0, 0), (0, 1), (1, 2), (2, 0)},
          [{0, 1, 2}, {0, 1}, {1, 2}], [[-1, 1, 3], [0, -2, 1], [3, 2, -2]], stats, full=True)
    check(graph, (1, 0, 2), set(), [], [], stats, full=True)
    order = (0, 2, 3, 1)
    graph = [list(order[order.index(x)+1:]) for x in range(4)]
    weights = [[1]*4, [-1]*4, [0, 0, -2, 3], [0, 0, 1, 2]]
    assert check(graph, order, paths(2), [set(order)]*4, weights, stats, full=True) == (1, 1)
    return stats


def larger():
    """Section 254 at n=8, then seeded directed examples through four middle roles."""
    stats, rng = Counter(), Random(182)
    order = tuple(range(8))
    paired = [[y for y in order if x//2 != y//2] for x in order]
    signed = [[(1, -2, 3, -1, 2)[(x+2*i) % 5] for x in order] for i in range(5)]
    for weights in ([[1]*8]*5, signed):
        r, total = check(paired, order, paths(3), [set(order)]*5, weights, stats)
        assert r == 1
        if weights is not signed:
            assert total == 8*120+8*6*24
        print('paired rank and total', r, total)
    for n in range(4, 9):
        for p in range(1, min(n-2, 4)+1):
            for trial in range(4):
                order = tuple(rng.sample(range(n), n))
                graph = [[y for y in order if x != y and rng.randrange(5) <= trial] for x in range(n)]
                weights = [[rng.randrange(-3, 4) for _ in order] for _ in range(p+2)]
                masks = [{x for x in order if not trial % 2 or rng.randrange(4)} for _ in weights]
                check(graph, order, paths(p), masks, weights, stats)
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('binary rectangles by rational rank', dict(rectangles()))
    print('full and pruned', dict(small()))
    print('pruned only', dict(larger()))
