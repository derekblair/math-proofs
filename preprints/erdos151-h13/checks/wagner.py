"""Independent rooted verification of the locally Wagner branch (orders 63 and 64).

The root has index 8. Its neighbors 0..7 induce the Wagner graph W.
Distance-two vertices are identified by their masks of neighbors in W.
See README.md for the proof of coverage and the last two partial cases.
"""
from collections import Counter
from itertools import combinations, permutations


def bits(mask):
    while mask:
        yield (mask & -mask).bit_length() - 1
        mask &= mask - 1


def bit(i):
    return 1 << i


def mask(vertices):
    return sum(bit(x) for x in vertices)


def adjacent(i, j):
    return (i - j) % 8 in (1, 4, 7)


W = range(8)
N = [mask(j for j in W if adjacent(i, j)) for i in W]
SQUARE = 51  # 0, 1, 4, 5
PAIRS = tuple(combinations(W, 2))


def witness_table():
    """In the link at x, put the root at 0 and permute its three neighbors."""
    result = {}
    for x in W:
        for order in permutations(bits(N[x])):
            labels = {}
            for v in (2, 3, 5, 6):
                key = mask(order[i] for i, u in enumerate((1, 4, 7)) if adjacent(v, u))
                labels[key] = v
            assert len(labels) == 4
            assert sorted(k.bit_count() for k in labels) == [1, 1, 2, 2]
            for a, b in permutations(labels, 2):
                result.setdefault((x, a, b), set()).add(adjacent(labels[a], labels[b]))
    return result


def constraints():
    # Each feature needs exactly two witnesses. An edge within W has the
    # root as its third common neighbor, since W itself is triangle-free.
    features = {}
    for m in range(1, 256):
        if not all((m & N[x]).bit_count() in (1, 2) for x in bits(m)):
            continue
        uses = [('single' if (m & N[x]).bit_count() == 1 else 'double', x)
                for x in bits(m)]
        uses += [(x, y) for x, y in combinations(bits(m), 2) if adjacent(x, y)]
        features[m] = uses
    witness = witness_table()
    states = {}
    for a, b in combinations(features, 2):
        allowed = {False, True}
        for x in bits(a & b):
            allowed &= witness.get((x, N[x] & a, N[x] & b), set())
        states[a, b] = allowed
    return features, states


def covers(features, states):
    """Choose a remaining feature. Branch on its first remaining contributor."""
    compatible = {m: 0 for m in features}
    for (a, b), allowed in states.items():
        if allowed:
            compatible[a] |= bit(b)
            compatible[b] |= bit(a)
    providing = {}
    for m, uses in features.items():
        for f in uses:
            providing[f] = providing.get(f, 0) | bit(m)
    assert len(features) == 90 and len(providing) == 28
    demand = {f: 2 for f in providing}

    def visit(available, chosen):
        options = None
        for f, left in demand.items():
            if not left:
                continue
            candidates = providing[f] & available
            if candidates.bit_count() < left:
                return
            if options is None or candidates.bit_count() < options.bit_count():
                options = candidates
        if options is None:
            yield tuple(sorted(chosen))
            return
        for m in bits(options):
            available &= ~bit(m)
            remaining = available & compatible[m]
            for f in features[m]:
                demand[f] -= 1
                if not demand[f]:
                    remaining &= ~providing[f]
            yield from visit(remaining, chosen + (m,))
            for f in features[m]:
                demand[f] += 1

    yield from visit(mask(features), ())


def initial(cover, states):
    """Keep separate rows of forced edges and forced nonedges."""
    n = len(cover) + 9
    edges = [0] * n
    absent = [bit(i) for i in range(n)]
    for i, j in combinations(range(n), 2):
        if j < 8:
            allowed = {adjacent(i, j)}
        elif j == 8:
            allowed = {True}
        elif i < 8:
            allowed = {bool(cover[j - 9] & bit(i))}
        elif i == 8:
            allowed = {False}
        else:
            allowed = states[cover[i - 9], cover[j - 9]]
        assert allowed
        if len(allowed) == 1:
            dst = edges if True in allowed else absent
            dst[i] |= bit(j)
            dst[j] |= bit(i)
    return edges, absent


def local_templates():
    words = {mask(k for k, (x, y) in enumerate(PAIRS) if adjacent(p[x], p[y]))
             for p in permutations(W)}
    assert len(words) == 2520
    table = {pair: mask(i for i, word in enumerate(words) if word & bit(k))
             for k, pair in enumerate(PAIRS)}
    return words, table


def close(edges, absent, table, *, partial):
    """Require every known subset of a neighborhood to extend to W.

    Unseen neighbors occupy the unused positions. A pair is decided only
    if all still compatible labelings agree. No global extension is assumed.
    """
    n = len(edges)
    while True:
        changed = False
        for x, row in enumerate(edges):
            if row.bit_count() > 8 or row & absent[x]:
                return False
            if row.bit_count() == 8:
                missing = ((1 << n) - 1) ^ row
                changed |= absent[x] != missing
                absent[x] = missing
                for y in bits(missing):
                    absent[y] |= bit(x)
            elif not partial:
                continue
            neighbors = list(bits(row))
            choices = (1 << 2520) - 1
            unknown = []
            for (i, j), allowed in table.items():
                if j >= len(neighbors):
                    continue
                u, v = neighbors[i], neighbors[j]
                if edges[u] & bit(v):
                    choices &= allowed
                elif absent[u] & bit(v):
                    choices &= ~allowed
                else:
                    unknown.append((u, v, allowed))
                if not choices:
                    return False
            for u, v, allowed in unknown:
                if not choices & allowed:
                    dst = absent
                elif not choices & ~allowed:
                    dst = edges
                else:
                    continue
                dst[u] |= bit(v)
                dst[v] |= bit(u)
                changed = True
        if not changed:
            return True


def protected34(cover, edges, absent):
    deleted = SQUARE | bit(8) | mask(i + 9 for i, m in enumerate(cover) if m & SQUARE)
    for u, row in enumerate(edges):
        if deleted & bit(u) or (deleted & row).bit_count() < 5:
            continue
        if all((row & bit(s)) or (absent[u] & bit(s) and row & edges[s])
               for s in bits(SQUARE)):
            return True
    return False


def fourth_layer_impossible(edges, absent, words):
    # A new neighbor beyond the two-ball would have to be adjacent to
    # every vertex of its connected cubic outer layer. That layer is not W.
    assert len(edges) == 17
    assert all((a | b) == (1 << 17) - 1 for a, b in zip(edges, absent))
    outer = [row >> 9 for row in edges[9:]]
    assert all(row.bit_count() == 7 for row in edges[9:])
    assert all(row.bit_count() == 3 for row in outer)
    reached = 1
    for _ in W:
        for i in bits(reached):
            reached |= outer[i]
    assert reached == 255
    assert mask(k for k, (x, y) in enumerate(PAIRS) if outer[x] & bit(y)) not in words


# Color strings in lexicographic undirected edge order, found by branching
# on one edge and propagating the third color constraint in each triangle.
COLORS = {
    (3, 6, 12, 24, 48, 51, 96, 102, 129, 153, 192, 204):
        "000000000011010000101000110010110110010010110011111000011010100001010010010110101010",
    (29, 58, 71, 116, 142, 163, 209, 232):
        "00000000001010100000010011000011101001110011101111111110010110100000",
    (23, 46, 92, 113, 139, 184, 197, 226):
        "00000000001101000001000010100011011001101011010111111011011001011000",
}


def check_coloring(cover, edges, words):
    for row in edges:
        a = list(bits(row))
        assert len(a) == 8
        assert mask(k for k, (i, j) in enumerate(PAIRS) if edges[a[i]] & bit(a[j])) in words
    pairs = [(i, j) for i, j in combinations(range(len(edges)), 2) if edges[i] & bit(j)]
    colors = dict(zip(pairs, COLORS[cover], strict=True))
    assert set(colors.values()) == {'0', '1'}
    for triple in combinations(range(len(edges)), 3):
        tri = list(combinations(triple, 2))
        if all(e in colors for e in tri):
            assert len({colors[e] for e in tri}) == 2


def main():
    squares = {mask(s) for s in combinations(W, 4)
               if all((N[i] & mask(s)).bit_count() == 2 for i in s)}
    assert squares == {((SQUARE << i) | (SQUARE >> (8 - i))) & 255 for i in W}
    features, states = constraints()
    assert all(m == SQUARE for m in features if m & SQUARE == SQUARE)
    words, table = local_templates()
    catalog = list(covers(features, states))
    assert len(catalog) == len(set(catalog)) == 4510
    square, full = Counter(), Counter()
    for cover in catalog:
        if SQUARE in cover:
            g, excluded = initial(cover, states)
            if protected34(cover, g, excluded):
                square['direct'] += 1
            elif not close(g, excluded, table, partial=False):
                square['inconsistent'] += 1
            else:
                assert protected34(cover, g, excluded)
                square['propagated'] += 1
        g, excluded = initial(cover, states)
        if not close(g, excluded, table, partial=True):
            full['inconsistent'] += 1
        elif min(map(int.bit_count, g)) < 8:
            fourth_layer_impossible(g, excluded, words)
            full['outer layer'] += 1
        else:
            check_coloring(cover, g, words)
            full[len(g)] += 1
    print('Rooted covers', len(catalog), dict(full))
    print('Second cone', sum(square.values()), dict(square))
    assert full == {'inconsistent': 4505, 'outer layer': 2, 17: 2, 21: 1}
    assert square == {'direct': 1342, 'inconsistent': 18, 'propagated': 1}


if __name__ == '__main__':
    main()
