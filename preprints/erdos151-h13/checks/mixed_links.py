"""Independent finite check for the order-63 link and pairing rules.

Each graph is a tuple of neighbor masks. Deleting any vertex preserves the
upper degree bound and triangle freedom. Try all legal extensions of each
smaller representative, pruning only degrees that cannot reach two even
by order ten. No graph library or external catalog is used.
"""
from itertools import combinations, permutations, product


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def canonical(g):
    """An invariant adjacency word after equitable refinement and branching."""
    n = len(g)
    def refine(cells):
        while True:
            parts = []
            for cell in cells:
                if cell.bit_count() == 1:
                    parts.append(cell)
                    continue
                groups = {}
                for v in vertices(cell):
                    signature = tuple((g[v] & block).bit_count() for block in cells)
                    groups[signature] = groups.get(signature, 0) | (1 << v)
                parts.extend(groups[k] for k in sorted(groups))
            if len(parts) == len(cells):
                break
            cells = parts

        choices = [(cell.bit_count(), i, cell) for i, cell in enumerate(cells)
                   if cell.bit_count() > 1]
        if not choices:
            order = [c.bit_length() - 1 for c in cells]
            return tuple(sum(((g[v] >> u) & 1) << j for j, u in enumerate(order))
                         for v in order)

        _, i, cell = min(choices)
        # Two vertices with the same open neighborhood are interchangeable.
        seen = set()
        words = []
        for v in vertices(cell):
            if g[v] not in seen:
                seen.add(g[v])
                bit = 1 << v
                words.append(refine(cells[:i] + [bit, cell ^ bit] + cells[i+1:]))
        return min(words)

    return refine([(1 << n) - 1])


def extensions(g):
    n = len(g)
    available = [v for v, row in enumerate(g) if row.bit_count() < 4]
    for k in range(min(len(available), 4) + 1):
        if k + 9 - n < 2:
            continue
        for subset in combinations(available, k):
            mask = sum(1 << u for u in subset)
            if any(g[u] & mask for u in subset):
                continue
            h = tuple(row | (((mask >> v) & 1) << n) for v, row in enumerate(g)) + (mask,)
            if all(row.bit_count() + 9 - n >= 2 for row in h):
                yield h


def passes(g, high, middle):
    n = len(g)
    for x, y in combinations(high, 2):
        if (g[x] >> y) & 1:
            continue
        if g[x] | g[y] | (1 << x) | (1 << y) != (1 << n) - 1:
            return False
    def safe(u, v):
        return not ((g[u] >> v) & 1) and (u in high or v in high or g[u] & g[v])
    for x in high:
        for y in (high | middle) - {x}:
            if not safe(x, y):
                continue
            extra = [v for v in range(n) if v != x and v != y and safe(x, v) and safe(y, v)]
            if any(safe(u, v) for u, v in combinations(extra, 2)):
                return False
    return True


def census():
    catalog = {()}
    choices = []
    for n in range(1, 11):
        catalog = {canonical(h) for g in catalog for h in extensions(g)}
        if n < 8:
            continue
        generated = admissible = sources = 0
        for g in catalog:
            if min(map(int.bit_count, g)) < 2:
                continue
            generated += 1
            assert all(not (g[x] & g[y]) for x, row in enumerate(g) for y in vertices(row))
            low, middle, high = [{i for i, row in enumerate(g) if row.bit_count() == k}
                                  for k in (2, 3, 4)]
            assert len(low | middle | high) == n
            if not passes(g, high, middle):
                continue
            admissible += 1
            deficit = len(low) - len(high)
            rich = sum(len(low.intersection(vertices(g[v]))) >= 3 for v in high)
            if deficit < 0:
                assert (n, len(low), len(high)) == (9, 0, 1)
                sources += 1
            if n >= 9 and rich:
                assert deficit > rich
            if deficit == 0:
                for root in high:
                    assert high.isdisjoint(vertices(g[root]))
                    choices.append((g, root))
        print(n, generated, admissible, sources, flush=True)
        assert (generated, admissible, sources) == {
            8: (71, 44, 0), 9: (305, 122, 2), 10: (1853, 392, 0)}[n]
    return choices


def compatible(g, x, a, h, y, b):
    for i, j in combinations(range(4), 2):
        if g[a[i]].bit_count() == g[a[j]].bit_count() == 3:
            if h[b[i]] & h[b[j]] & ~(1 << y):
                return False
        if h[b[i]].bit_count() == h[b[j]].bit_count() == 3:
            if g[a[i]] & g[a[j]] & ~(1 << x):
                return False
    return True


def check_pairs(choices):
    tested = survivors = 0
    pairs, links = set(), set()
    for (g, x), (h, y) in product(choices, repeat=2):
        a = tuple(vertices(g[x]))
        for b in permutations(vertices(h[y])):
            tested += 1
            if not compatible(g, x, a, h, y, b):
                continue
            survivors += 1
            pairs.add((g, x, h, y))
            links.update((g, h))
            assert sum(g[u].bit_count() == h[v].bit_count() == 2
                       for u, v in zip(a, b)) == 1
            for link in (g, h):
                low = [v for v, row in enumerate(link) if row.bit_count() == 2]
                assert len(link) == 8 and len(low) == 2
                assert not (link[low[0]] & (1 << low[1]))
    # The labeled diagram on page 3 has exactly this canonical form.
    assert links == {canonical((112, 112, 192, 192, 131, 131, 15, 60))}
    print('marked, tested, surviving, ordered pairs, link types')
    print(len(choices), tested, survivors, len(pairs), len(links))
    assert (len(choices), tested, survivors, len(pairs), len(links)) == (10, 2400, 64, 4, 1)


if __name__ == '__main__':
    print('order, generated, admissible, negative')
    check_pairs(census())
