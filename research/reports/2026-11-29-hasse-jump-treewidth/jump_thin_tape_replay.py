"""Check the numerical thin-set query and its value and witness decoders."""

from collections import Counter
from graphlib import TopologicalSorter
from itertools import combinations, product

from jump_c6_code_replay import check_code
from jump_c6_projection_replay import cost_by_mask
from jump_dag_tape_replay import read
from jump_has_tw_eth_c6_replay import acyclic
from jump_thin_replay import hits, instance, lifted, matching_by_peeling


def build(q, table):
    """Scan all numbered pairs using zero for absence and j+1 for a column."""
    core = 2*q + 1
    n = core + 2*q*len(table)

    def local(v):
        cell, kind = divmod(v - core, 2)
        c, r = divmod(cell, q)
        code = table[c][r]
        j = code - 1 if code else r
        return c, r, kind, code, (r if kind else q+j), (q+j+1 if kind else r)

    def arc(x, y):
        if x < core:
            return q <= x < y if y < core else x == local(y)[4]
        c, r, b, code, _, end = local(x)
        if y < core:
            return end == y
        d, s, a, *_ = local(y)
        return c == d and (r != s or (b != a and not code))

    return n, [(x, y) for x in range(n) for y in range(n) if arc(x, y)]


def stamp(q, n, arcs, v):
    core = 2*q + 1
    span = len(arcs) + 1

    def start(x):
        return 0 if x < core else (x-core) // (2*q)

    i, bit = divmod(v, 2)
    if i < n:
        name = i if i < core else core + (i-core) % (2*q)
        return start(i)*span, 1 + 2*name + bit
    k, side = divmod(i-n, 2)
    x, y = arcs[k]
    return max(start(x), start(y))*span + k, 1 + 2*(4*q+1) + 2*side + bit


def sweep(rows, times, colours):
    """Compile the tail first. The first contact is the outermost link."""
    order = list(range(len(rows)))
    for time in times:
        order = [v for v in order if times[v] >= time] + [v for v in order if times[v] < time]
    assert order == sorted(range(len(rows)), key=times.__getitem__, reverse=True)
    index = {v: i for i, v in enumerate(order)}
    tape = [(0, 0, 0)]
    for v in reversed(order):
        tail = [x for x in order if index[v] < index[x]]
        assert tail == order[index[v]+1:]
        key = colours[v]
        tape.extend([(3, key, 0), (1, key, v), (2, 0, 0)])
        contacts = [(4, key, colours[u]) for u in tail if rows[v][u]]
        contacts.extend((4, colours[u], key) for u in tail if rows[u][v])
        tape.extend(reversed(contacts))
    return tape


def recover_paths(size, arcs):
    """Reconstruct the matrix after dropping it from a directed query."""
    children = [set() for _ in range(size)]
    vertices = TopologicalSorter()
    for x, y in arcs:
        children[x].add(y)
        vertices.add(y, x)
    for x in reversed(list(vertices.static_order())):
        for y in tuple(children[x]):
            children[x].update(children[y])
    return {(x, y) for x, ys in enumerate(children) for y in ys}


def expected_tape(bags, edges):
    """Attach each arc to its later endpoint using the semantic intervals."""
    order = sorted(range(len(bags)), key=lambda v: (bags[v][0], -v))
    ranks = {v: i for i, v in enumerate(order)}
    incoming = [[] for _ in bags]
    for x, y in edges:
        a, b = sorted((x, y), key=ranks.__getitem__)
        incoming[b].append((ranks[a], 1+bags[x][2], 1+bags[y][2]))
    yield 0, 0, 0
    for v in order:
        key = 1 + bags[v][2]
        yield 3, key, 0
        yield 1, key, v
        yield 2, 0, 0
        # At height two a vertex can only receive links or only send them.
        for _, x, y in sorted(incoming[v]):
            yield 4, x, y


def interpret(k, tape, symmetric):
    """Evaluate both readings of the linear tape using entire colour classes."""
    assert tape[0] == (0, 0, 0)
    owners = [set() for _ in range(k)]
    edges, seen = set(), set()
    pending = None
    for op, i, j in tape[1:]:
        assert i in range(k) and (pending is None) == (op != 2)
        if op == 1:
            assert j not in seen
            pending = i, j
        elif op == 2:
            assert (i, j) == (0, 0)
            label, v = pending
            seen.add(v)
            owners[label].add(v)
            pending = None
        elif op == 3:
            assert i and j == 0
            owners[j].update(owners[i])
            owners[i].clear()
        else:
            assert op == 4 and j in range(k) and i != j
            edges.update(product(owners[i], owners[j]))
            if symmetric:
                edges.update(product(owners[j], owners[i]))
    assert pending is None
    return seen, edges, len(owners[0])


def maximum_sets(n, arcs):
    """Enumerate every maximum induced DAG with no row or quota assumptions."""
    for size in reversed(range(n+1)):
        found = False
        for subset in combinations(range(n), size):
            keep = set(subset)
            if acyclic(n, [(x, y) for x, y in arcs if x in keep and y in keep]):
                found = True
                yield keep
        if found:
            return


def realize(size, edges, pairs):
    """Expand a topological order after contracting the prescribed bumps."""
    owner = {2*j+1: 2*i for i, j in pairs.items()}
    assert len(owner) == len(pairs)
    blocks = TopologicalSorter()
    for v in range(size):
        if v not in owner:
            blocks.add(v)
    for x, y in edges:
        target = owner.get(y, y)
        if x != target:
            blocks.add(target, x)
    for v in blocks.static_order():
        yield v
        if v % 2 == 0 and v//2 in pairs:
            yield 2*pairs[v//2] + 1


def decode(q, table, n, order):
    removed = {i for i in range(n) if order.index(2*i) + 1 != order.index(2*i+1)}
    word = []
    for r in range(q):
        demands = []
        for c, row in enumerate(table):
            u = 2*q+1 + 2*(c*q+r)
            if u not in removed and u+1 not in removed:
                demands.append(row[r])
        word.append(demands[0] - 1 if demands and demands[0] else r)
    accepted = all(any(code == word[r]+1 for r, code in enumerate(row)) for row in table)
    return removed, word, accepted


def check(q, table, stats):
    m = len(table)
    sets = [[code-1 if code else None for code in row] for row in table]
    yes = hits(q, sets)
    arcs, intervals = instance(q, sets)
    n, scan = build(q, table)
    assert n == len(intervals) and scan == arcs
    rows, adj = check_code(n, scan)
    size = len(rows)
    edges = {(2*i, 2*j+1) for i, neighbours in enumerate(adj) for j in neighbours}
    bags = lifted(arcs, intervals, 4*q+1)
    times, colours = zip(*(stamp(q, n, scan, v) for v in range(size)))
    assert list(zip(times, colours)) == [(lo, key+1) for lo, _, key in bags]
    tape = sweep(rows, times, colours)
    assert tape == list(expected_tape(bags, edges))
    assert len(tape) == 1 + 3*size + len(edges) <= (size+1)**2
    assert size + len(tape) + 1 <= 98*(q+m+1)**8
    for symmetric in (False, True):
        vertices, actual, retired = interpret(8*q+7, tape, symmetric)
        assert vertices == set(range(size)) and retired == size - len(set(colours))
        assert actual == (edges | {(y, x) for x, y in edges} if symmetric else edges)
        if not symmetric:
            assert recover_paths(size, actual) == edges
            stats["matrix entries"] += size**2
            if size <= 30:
                assert read(size, tape, stats) == (edges, edges)
                stats["DAG floods"] += 1
    stats["tables"] += 1
    stats["yes" if yes else "no"] += 1
    stats["arcs"] += len(arcs)
    stats["retirements"] += retired
    stats["instructions"] += len(tape)
    stats["largest target"] = max(stats["largest target"], size)

    maximum = list(maximum_sets(n, arcs))
    best = len(maximum[0]) + 2*len(arcs)
    if n <= 11:
        assert best == matching_by_peeling(adj)
        stats["matching optima"] += 1
    jumps = size - 1 - best
    quota = 2*q + 1 + 2*m
    assert (jumps + 1 + quota == 2*n + 2*len(arcs)) == yes
    if size <= 10:
        # For small targets solve the jump problem directly over order ideals.
        costs = cost_by_mask(n, rows)
        assert min(low for low, _, _ in costs.values()) == jumps
        assert {mask for mask, (low, _, _) in costs.items() if low == jumps} == {
            sum(1 << v for v in keep) for keep in maximum
        }
        stats["order-ideal optima"] += 1
    stats["multiple projections"] += len(maximum) > 1
    for keep in maximum:
        # Read the first demand from the original optional cells and the
        # semantic vertex enumeration, independently of numerical deletions.
        expected = list(range(q))
        locals_at = iter(range(2*q+1, n))
        demands = [[] for _ in range(q)]
        for row in sets:
            for r, col in enumerate(row):
                if {next(locals_at), next(locals_at)} <= keep:
                    assert col is not None
                    demands[r].append(col)
        for r, requested in enumerate(demands):
            if requested:
                expected[r] = requested[0]
                stats["repeated demands"] += len(requested) > 1
            else:
                stats["fallback rows"] += 1
        pairs = {i: i for i in keep | set(range(n, size//2))}
        # For each deleted head, move one private lower endpoint to its
        # unmatched upper copy. These optima need not bump private pairs.
        alternate = pairs.copy()
        unused = set(range(n)) - keep
        for k, (_, y) in enumerate(arcs):
            if y in unused:
                alternate[n + 2*k + 1] = y
                unused.remove(y)
        stats["maximum projections"] += 1
        for selection in ([pairs, alternate] if pairs != alternate else [pairs]):
            order = list(realize(size, edges, selection))
            assert sorted(order) == list(range(size))
            pos = {x: i for i, x in enumerate(order)}
            assert all(pos[x] < pos[y] for x, y in edges)
            bumps = {(x, y) for x, y in zip(order, order[1:]) if rows[x][y]}
            assert bumps == {(2*x, 2*y+1) for x, y in selection.items()}
            assert size - 1 - len(bumps) == jumps
            removed, word, accepted = decode(q, table, n, order)
            assert removed == set(range(n)) - keep
            assert word == expected
            assert accepted == yes and all(j in range(q) for j in word)
            assert all(any(col == word[r] for r, col in enumerate(row)) for row in sets) == yes
            stats["optimal lists"] += 1
            stats["off-diagonal lists"] += selection != pairs


def main():
    stats = Counter()
    for q, limit in enumerate((3, 4, 2, 1)):
        rows = tuple(product(range(q+1), repeat=q))
        for m in range(limit+1):
            for table in product(rows, repeat=m):
                check(q, table, stats)
    check(2, [(2, 0), (2, 1), (0, 2)], stats)
    check(2, [(1, 0), (2, 0), (0, 2)], stats)
    assert stats["tables"] == 193 and stats["multiple projections"] and stats["off-diagonal lists"]
    print(dict(stats))


if __name__ == "__main__":
    main()
