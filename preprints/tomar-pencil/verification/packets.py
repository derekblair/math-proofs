"""Exhaust the zero-edge packets without reading archived census records."""

from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb

EDGES = [(a, b) for a, b in combinations(range(9), 2) if a // 3 != b // 3]
ENDPOINTS = [(1 << a) | (1 << b) for a, b in EDGES]
ALL = (1 << 27) - 1


def bits(n):
    while n:
        low = n & -n
        yield low.bit_length() - 1
        n -= low


def mask(indices):
    return sum(1 << i for i in indices)


BLOCKS = {
    mask(i for i, (a, b) in enumerate(EDGES) if missing not in (a // 3, b // 3))
    for missing in range(3)
}


def placements(packet):
    """Fill row-major. Put the least edge first, then sort row and column zero."""
    first, *rest = bits(packet)
    cells = [first]

    def fill(remaining):
        if not remaining:
            yield tuple(cells)
            return
        r, c = divmod(len(cells), 3)
        blocked = 0
        for i in cells[3*r:] + cells[c::3]:
            blocked |= ENDPOINTS[i]
        for k, e in enumerate(remaining):
            if ENDPOINTS[e] & blocked:
                continue
            if (r == 0 and e < cells[-1]) or (c == 0 and e < cells[-3]):
                continue
            cells.append(e)
            yield from fill(remaining[:k] + remaining[k+1:])
            cells.pop()

    yield from fill(rest)


def normalize(cells):
    r, c = divmod(cells.index(min(cells)), 3)
    rows = sorted(range(3), key=lambda i: cells[3*i+c])
    cols = sorted(range(3), key=lambda j: cells[3*r+j])
    return tuple(cells[3*i+j] for i in rows for j in cols)


def transpose(cells):
    return cells[::3] + cells[1::3] + cells[2::3]


def permutations_of_edges():
    for order, x, y, z in product(permutations(range(3)), repeat=4):
        g = [3*order[i] + j for i, part in enumerate((x, y, z)) for j in part]
        yield tuple(EDGES.index(tuple(sorted((g[a], g[b])))) for a, b in EDGES)


def inverse(g):
    return tuple(g.index(i) for i in range(27))


def compose(f, g):
    return tuple(f[i] for i in g)


def image(packet, g):
    return mask(g[i] for i in bits(packet))


def inventory():
    """Map each feasible mask to its least translate and a transporter back."""
    group = list(permutations_of_edges())
    assert len(set(group)) == 1296
    seen = bytearray(1 << 27)
    shapes, labelled = 0, 0
    representatives, known = {}, {}
    for subset in combinations(range(27), 9):
        start = mask(subset)
        if seen[start]:
            continue
        orbit, fix = {}, []
        for g in group:
            y = sum(1 << g[i] for i in subset)
            if y == start:
                fix.append(g)
            orbit[y] = g
            seen[y] = 1
        shapes += 1
        labelled += len(orbit)
        rep = min(orbit)
        if rep in BLOCKS:
            continue
        grids = tuple(placements(rep))
        if not grids:
            continue
        back = inverse(orbit[rep])
        stabilizer = [compose(compose(orbit[rep], g), back) for g in fix]
        representatives[rep] = (grids, stabilizer)
        for y, g in orbit.items():
            known[y] = (rep, compose(g, back))
    assert labelled == comb(27, 9)
    print("Single packets", shapes, len(representatives), len(known), flush=True)
    return representatives, known


def partitions(representatives, known):
    """Distinguish the least packet orbit. Test every possible tied anchor."""
    identity = tuple(range(27))
    for x, (_, stabilizer) in sorted(representatives.items()):
        remaining = ALL ^ x
        first, *rest = bits(remaining)
        for subset in combinations(rest, 8):
            q = (1 << first) + mask(subset)
            r = remaining ^ q
            if q not in known or r not in known:
                continue
            if min(known[q][0], known[r][0]) < x:
                continue
            baseline = min(q, r)
            automorphisms = []
            for anchor in (x, q, r):
                if known[anchor][0] != x:
                    continue
                trans = known[anchor][1] if anchor != x else identity
                mate = q if anchor != q else x
                for h in stabilizer:
                    g = compose(trans, h)
                    z = image(mate, inverse(g))
                    key = min(z, z ^ remaining)
                    if key < baseline:
                        break
                    if key == baseline:
                        automorphisms.append(g)
                else:
                    continue
                break
            else:
                assert identity in automorphisms
                yield (x, q, r), automorphisms


def grid_lookup(representatives, known):
    @lru_cache(None)
    def grids(x):
        rep, g = known[x]
        return sorted(normalize(tuple(g[i] for i in t)) for t in representatives[rep][0])
    return grids


def ordinals(packet, group, grids):
    """Enumerate orbits on the grid product, using every compatible plane lift."""
    a, b, c = map(grids, packet)
    if len(group) == 1:
        # The even flips make the first two grids the lesser of each transpose pair.
        rows = [i for i, t in enumerate(a) if t < transpose(t)]
        cols = [j for j, t in enumerate(b) if t < transpose(t)]
        return [(i*len(b)+j)*len(c)+k for i, j, k in product(rows, cols, range(len(c)))]

    index = {x: {t: i for i, t in enumerate(grids(x))} for x in packet}
    weight = dict(zip(packet, (len(b)*len(c), len(c), 1)))
    moves = []
    for g in group:
        targets = [image(x, g) for x in packet]
        for flip in (0, 3, 5, 6):
            move = []
            for d, x in enumerate(targets):
                values = []
                for t in grids(packet[d]):
                    u = tuple(g[i] for i in t)
                    if flip & (1 << d):
                        u = transpose(u)
                    values.append(weight[x] * index[x][normalize(u)])
                move.append(values)
            moves.append(move)

    seen = bytearray(len(a) * len(b) * len(c))
    result = []
    for n, done in enumerate(seen):
        if done:
            continue
        result.append(n)
        ij, k = divmod(n, len(c))
        i, j = divmod(ij, len(b))
        for u, v, w in moves:
            seen[u[i]+v[j]+w[k]] = 1
    return result
