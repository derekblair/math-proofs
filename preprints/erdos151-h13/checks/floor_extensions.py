"""Classify the tight cores at order twenty and check all three floor exceptions."""
from functools import lru_cache
from itertools import combinations

# Proven floors from the coefficient table in RamseyEdges.lean, below cutoff.
FLOORS = (
    (0,),
    (0, 0, 1),
    (0, 0, 0, 1, 2, 5),
    (0, 0, 0, 0, 1, 2, 3, 6, 10),
    (0, 0, 0, 0, 0, 1, 2, 3, 4, 7, 10, 15, 20, 26),
    (0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 8, 11, 15, 20, 25, 31, 38),
)


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def canonical_order(graph):
    """Individualize a smallest nonsingleton cell after equitable refinement."""
    def refine(cells):
        while True:
            masks = [sum(1 << x for x in cell) for cell in cells]
            split = []
            for cell in cells:
                parts = {}
                for x in cell:
                    key = tuple((graph[x] & m).bit_count() for m in masks)
                    parts.setdefault(key, []).append(x)
                split.extend(parts[key] for key in sorted(parts))
            if len(split) == len(cells):
                return split
            cells = split

    def visit(cells):
        cells = refine(cells)
        choices = [(len(c), i) for i, c in enumerate(cells) if len(c) > 1]
        if not choices:
            order = [c[0] for c in cells]
            return tuple(sum(1 << j for j, y in enumerate(order) if graph[x] >> y & 1)
                         for x in order), tuple(order)
        _, i = min(choices)
        cell = cells[i]
        return min(visit(cells[:i] + [[v], [w for w in cell if w != v]] + cells[i + 1:])
                   for v in cell)
    return visit([list(range(len(graph)))]) if graph else ((), ())


def canonical(graph):
    return canonical_order(graph)[0]


def independent_sets(graph, cap):
    sets = [[] for _ in range(cap + 1)]
    def visit(pool, mask, size):
        sets[size].append(mask)
        if size == cap:
            return
        while pool:
            bit = pool & -pool
            pool ^= bit
            visit(pool & ~graph[bit.bit_length() - 1], mask | bit, size + 1)
    visit((1 << len(graph)) - 1, 0, 0)
    return sets


def extensions(graph, cap, degree, total, minimum):
    """Adjoin a root and its independent neighbors, with total cross edges."""
    n = len(graph)
    sets = independent_sets(graph, cap - 1)
    options = sorted((m for size, group in enumerate(sets) if size >= max(0, minimum - 1)
                      for m in group), key=lambda m: (m.bit_count(), m))
    # A subset of j new neighbors can be extended in the core precisely by
    # independent sets avoiding their union. Record disjointness as bitsets.
    disjoint = {}
    for j in range(2, degree + 1):
        size = cap + 1 - j
        disjoint[j] = {m: sum(1 << i for i, ind in enumerate(sets[size]) if not m & ind)
                       for m in options}

    def search(start, chosen, remaining, eligible):
        slots = degree - len(chosen)
        if slots == 0:
            if remaining:
                return
            rows = list(graph)
            for i, mask in enumerate(chosen):
                for x in vertices(mask):
                    rows[x] |= 1 << (n + i)
                rows.append(mask | (1 << (n + degree)))
            rows.append(((1 << degree) - 1) << n)
            if all(minimum <= row.bit_count() <= cap for row in rows):
                yield tuple(rows)
            return
        for pos, m in eligible:
            if pos < start:
                continue
            size = m.bit_count()
            if slots * size > remaining:
                break
            if size + (slots - 1) * (cap - 1) < remaining:
                continue
            if any(common(disjoint[j], m, group)
                   for j in range(3, len(chosen) + 2)
                   for group in combinations(chosen, j - 1)):
                continue
            next_options = ([(i, x) for i, x in eligible if i >= pos
                             and not disjoint[2][m] & disjoint[2][x]]
                            if slots > 1 else ())
            yield from search(pos, chosen + (m,), remaining - size, next_options)

    yield from search(0, (), total, list(enumerate(options)))


def common(table, mask, group):
    bits = table[mask]
    for x in group:
        bits &= table[x]
    return bits


@lru_cache(None)
def graphs(cap, n, edges):
    if n >= len(FLOORS[cap]) or edges < FLOORS[cap][n] or 2 * edges > n * cap:
        return ()
    if edges == 0:
        return ((0,) * n,) if n <= cap else ()
    result = set()
    for degree in range(min(cap, 2 * edges // n) + 1):
        order = n - degree - 1
        if not 0 <= order < len(FLOORS[cap - 1]):
            continue
        for core_edges in range(FLOORS[cap - 1][order], edges - degree * degree + 1):
            for core in graphs(cap - 1, order, core_edges):
                for g in extensions(core, cap, degree, edges - degree - core_edges, degree):
                    result.add(canonical(g))
    return tuple(sorted(result))


def valid(graph, cap, edges):
    n = len(graph)
    return (sum(m.bit_count() for m in graph) == 2 * edges and
            all(m < 1 << n and not m >> i & 1 for i, m in enumerate(graph)) and
            all(bool(graph[x] >> y & 1) == bool(graph[y] >> x & 1)
                and not (graph[x] >> y & 1 and graph[x] & graph[y])
                for x, y in combinations(range(n), 2)) and
            not independent_sets(graph, cap + 1)[-1])


def minimum_root_cases(n, e):
    for d in range(2 * e // n + 1):
        q = n - 1 - d
        if q >= len(FLOORS[5]):
            continue
        for b in range(FLOORS[5][q], e - d * d + 1):
            yield d, q, b


def main():
    for n, e, d, bad in ((14, 20, 4, 36), (14, 20, 5, 43),
                         (15, 25, 4, 43), (15, 25, 5, 50)):
        cores = graphs(5, n, e)
        assert len(cores) == 1
        graph, = cores
        assert valid(graph, 5, e)
        assert not any(extensions(graph, 6, d, bad - d - e, 0))
        print(f'{n} vertices, {e} edges: one core, no degree-{d} extension at {bad} edges')

    # A second route at order 20 chooses a minimum-degree vertex and
    # does not require the deletion-count lemma or the minimum-degree lemma.
    for n, e in ((19, 36), (20, 43), (21, 50)):
        for d, q, b in minimum_root_cases(n, e):
            cores = graphs(5, q, b)
            for graph in cores:
                assert valid(graph, 5, b)
                assert not any(extensions(graph, 6, d, e - d - b, d))
            print(f'order {n}, root degree {d}, core ({q},{b}): {len(cores)}')
        witness = next(g for d, q, b in minimum_root_cases(n, e + 1)
                       for core in graphs(5, q, b)
                       for g in extensions(core, 6, d, e + 1 - d - b, d))
        assert valid(witness, 6, e + 1)
        # Verify the positive control again, without the independent-set recursion.
        assert all(any(witness[x] >> y & 1 for x, y in combinations(seven, 2))
                   for seven in combinations(range(n), 7))
        print(f'cap-six order {n}: excluded {e}; witness at {e + 1}:', witness)



if __name__ == '__main__':
    main()
