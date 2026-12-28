"""Replay the exclusion of doubles for six blanks and 21 private vertices."""
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, combinations_with_replacement, permutations, product
from operator import or_


B = range(6)
PAIRS = list(combinations(B, 2))
# Mark groups have sizes three or four and total 21.
SIZES = (4, 4, 4, 3, 3, 3)


def blank_graphs():
    # Test triangle freedom and independence number at most three.
    # Keep one representative of each orbit under all permutations of the six blanks.
    seen = set()
    for mask in range(1 << len(PAIRS)):
        if mask in seen:
            continue
        edges = [e for i, e in enumerate(PAIRS) if mask >> i & 1]
        adj = [0]*6
        for x, y in edges:
            adj[x] |= 1 << y
            adj[y] |= 1 << x
        if any(adj[x] & adj[y] for x, y in edges):
            continue
        independent = [s for s in range(64)
                       if all(not (s >> x & 1 and s & adj[x]) for x in B)]
        if any(s.bit_count() > 3 for s in independent):
            continue
        orbit = {sum(1 << PAIRS.index(tuple(sorted((p[x], p[y])))) for x, y in edges)
                 for p in permutations(B)}
        seen.update(orbit)
        yield edges, tuple(adj), independent, len(orbit)


def profiles(independent, size):
    # A private group is independent. Describe each member by its
    # independent set of blank neighbors, allowing repeated sets.
    # An independent blank subset plus the members it misses has cap four.
    by_degree = defaultdict(list)
    for group in combinations_with_replacement(independent, size):
        if all(s.bit_count()+sum(not s & g for g in group) <= 4 for s in independent):
            by_degree[tuple(sum(g >> x & 1 for g in group) for x in B)].append(group)
    return by_degree


def assignments(adj, tables):
    costs = [min(map(sum, table)) for table in tables]
    choices = [sorted(table, key=sum) for table in tables]

    def visit(layout, used, missed):
        k = len(layout)
        if k == 6:
            yield layout, used
            return
        # Every miss needs room for a positive neighbor. A blank's
        # independent neighborhood on blanks and private vertices uses
        # at most 6-m marks, so used+m <= 9. Each unplaced group adds at
        # least one to that sum, even if missed.
        room = 48-sum(used)-sum(m > 0 for m in missed)-sum(costs[k+1:])
        for contacts in choices[k]:
            if sum(contacts) > room:
                break
            # Permute marks of equal size. All double labels are tried below.
            if k not in (0, 3) and layout[-1] > contacts:
                continue
            new = tuple(a+b for a, b in zip(used, contacts))
            missing = tuple(a+(b == 0) for a, b in zip(missed, contacts))
            if all(u+(m > 0) <= 8 and u+m+5-k <= 9 for u, m in zip(new, missing)):
                yield from visit(layout+(contacts,), new, missing)

    yield from visit((), tuple(row.bit_count() for row in adj), (0,)*6)


def doubles(adj, independent, tables, layout, used, free):
    # Free blanks form a clique, so a double can meet at most one.
    assert all(adj[x] >> y & 1 for x, y in combinations(free, 2))
    for i, j in PAIRS:
        for hit in [None]+free:
            yield 'labels'
            # At a blank with one place the double must cover every miss.
            if hit is not None and used[hit] == 7 and any(
                    not layout[k][hit] for k in B if k not in (i, j)):
                continue
            # The missed blanks and these two groups have cap four. They
            # have at most 13 vertices, and deleting one closed neighborhood
            # leaves at most eight. All degrees of missed blanks are known.
            missed = 63 if hit is None else 63 ^ (1 << hit)
            total = missed.bit_count()+SIZES[i]+SIZES[j]
            if total > 13 or any((adj[z] & missed).bit_count()+layout[i][z]+layout[j][z] < total-9
                                 for z in B if z != hit):
                continue
            yield 'degree'
            # Restore the individual private vertices of both groups.
            # Two sharing a blank cannot be adjacent. If they also miss
            # the same independent triple, the five violate cap four.
            triples = [s for s in independent if s.bit_count() == 3 and s & missed == s]
            for left, right in product(tables[i][layout[i]], tables[j][layout[j]]):
                yield 'contacts'
                assert any(a & b and not (a | b) & s
                           for a, b in product(left, right) for s in triples)


def replay():
    graphs = orbits = 0
    counts = defaultdict(Counter)
    for edges, adj, independent, weight in blank_graphs():
        graphs += weight
        orbits += 1
        tables = {n: profiles(independent, n) for n in set(SIZES)}
        if not all(tables.values()):
            continue
        groups = [tables[n] for n in SIZES]
        for layout, used in assignments(adj, groups):
            free = [x for x in B if used[x] < 8]
            row = counts[len(edges), len(free)]
            row['layouts'] += 1
            row.update(doubles(adj, independent, groups, layout, used, free))
    assert (graphs, orbits) == (2812, 15)
    stages = ('layouts', 'labels', 'degree', 'contacts')
    totals = {key: tuple(row[s] for s in stages) for key, row in counts.items()}
    assert totals == {(3, 0): (1, 15, 3, 192), (3, 2): (6, 270, 0, 0),
                      (4, 2): (5, 225, 11, 60)}
    print('blank graphs', graphs, 'orbits', orbits)
    print('edges and free blanks, then', *stages)
    for key in sorted(totals):
        print(key, totals[key])
    # With no double, each of the seven remaining vertices has at least
    # three marks. This excludes 41 incidences at every residual edge count.
    assert 21+3*(34-6-21) == 42
    print('surviving double placements', 0, 'minimum incidences', 42)


def leaf_checks():
    # Independently check both contact lemmas with all colors labeled.
    # The matching is xf, yl, uv. Add xy for the path case.
    matching = ((0, 1), (2, 3), (4, 5))
    path = matching+((0, 2),)
    sets = [s for n in (1, 2, 3) for s in combinations(B, n)
            if all(x not in s or y not in s for x, y in path)]
    # Each blank has a private neighbor in the full group by cap four.
    # Distribute the two extra contacts and choose nonempty color masks.
    colors = [[s for s in range(1, 16) if s.bit_count() == n] for n in range(1, 4)]
    raw = clean = thin = 0
    for extra in product(range(3), repeat=6):
        if sum(extra) != 2:
            continue
        for a in product(*(colors[n] for n in extra)):
            raw += 1
            if any(a[i] & a[j] for i, j in path):
                continue
            clean += 1
            if any(reduce(or_, (a[i] for i in s)).bit_count() < len(s) for s in sets):
                continue
            thin += 1
            ends = a[1] | a[3]
            assert ends.bit_count() <= 2 and a[4] & ~ends and a[5] & ~ends
    assert (raw, clean, thin) == (162816, 15480, 192)
    print('full group, triangle free, cap four', raw, clean, thin)
    # With one contact per blank, a small group gives a proper three-coloring
    # without a monochromatic independent triple. Every pair of colors used
    # together must meet every independent triple for a silent double.
    triples = list(product(*matching))
    proper = [c for c in product(range(3), repeat=6) if all(c[x] != c[y] for x, y in matching)]
    valid = [c for c in proper if all(len({c[i] for i in s}) > 1 for s in triples)]
    assert (len(proper), len(valid)) == (216, 48)
    for a, b in product(valid, repeat=2):
        assert any(all(a[i] != a[j] and b[i] != b[j] for j in s) for s in triples for i in B)
    print('matching, proper, triple test, ordered pairs', len(proper), len(valid), len(valid)**2)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    replay()
    leaf_checks()
