"""Necessary conditions from the double and singleton directions."""

from itertools import combinations, permutations, product

from packets import ALL, EDGES, ENDPOINTS, bits, transpose


def deficits(packet):
    y = [3] * 9
    for e in bits(packet):
        a, b = EDGES[e]
        y[a] -= 1
        y[b] -= 1
    return y


def possible(p):
    ys = list(map(deficits, p))
    for x, y in zip(p, ys):
        for e in bits(ALL ^ x):
            a, b = EDGES[e]
            if not 1 <= y[a] + y[b] <= 3:
                return False
    return all(sum(a*b for a, b in zip(y, z)) % 2 == 0 for y, z in combinations(ys, 2))


def colorable(grid, y):
    """Proper edge coloring, with a prescribed count in the first two colors."""
    edges = [
        (a, b) for a, b in combinations(range(9), 2)
        if a // 3 != b // 3 and a % 3 != b % 3
        and not ENDPOINTS[grid[a]] & ENDPOINTS[grid[b]]
    ]
    needs = [3 - y[EDGES[e][0]] - y[EDGES[e][1]] for e in grid]
    used = [0] * 9

    def visit(j):
        if j == len(edges):
            return not any(needs)
        a, b = edges[j]
        for color in bits(15 ^ (used[a] | used[b])):
            step = int(color < 2)
            if step > min(needs[a], needs[b]):
                continue
            for v in (a, b):
                needs[v] -= step
                used[v] |= 1 << color
            if visit(j + 1):
                return True
            for v in (a, b):
                used[v] ^= 1 << color
                needs[v] += step
        return False

    return visit(0)


def surviving_grids(p, ranks, grids):
    arrays = list(map(grids, p))
    valid = []
    for i, choices in enumerate(arrays):
        y = deficits(p[(i+2) % 3])
        allowed = {j for j, g in enumerate(choices) if colorable(g, y)}
        if not allowed:
            return
        valid.append(allowed)
    for n in ranks:
        ij, k = divmod(n, len(arrays[2]))
        i, j = divmod(ij, len(arrays[1]))
        if i in valid[0] and j in valid[1] and k in valid[2]:
            yield n, (arrays[0][i], arrays[1][j], arrays[2][k])


def slots(g, flip):
    """Nine residual (row, zero) slots. A row used by the chosen edge is unavailable."""
    oriented = transpose(g) if flip else g
    free = []
    for i in range(3):
        unseen = 511
        for e in oriented[3*i:3*i+3]:
            unseen &= ~ENDPOINTS[e]
        assert unseen.bit_count() == 3
        free.extend((i, z) for z in bits(unseen))
    return [
        [[j for j, (i, w) in enumerate(free) if w == z and i != oriented.index(e)//3]
         for z in range(9)] for e in g
    ]


def candidates(chart, signs):
    """Each row covers three edges and three slots, one of each per packet."""
    u, v, w = [slots(g, flip) for g, flip in zip(chart, signs)]
    for a, b, c in product(range(9), repeat=3):
        covered = ENDPOINTS[chart[0][a]] | ENDPOINTS[chart[1][b]] | ENDPOINTS[chart[2][c]]
        if covered.bit_count() != 6:
            continue
        edges = (1 << a) | (1 << (9+b)) | (1 << (18+c))
        pairs = (1 << (9*a+b)) | (1 << (81+9*a+c)) | (1 << (162+9*b+c))
        for i, j, k in permutations(bits(511 ^ covered)):
            for x, y, z in product(u[a][i], v[b][j], w[c][k]):
                used = (1 << (27+x)) | (1 << (36+y)) | (1 << (45+z))
                yield edges | used, pairs


def projections(rows):
    """Exact covers of the 54 objects, recorded by the pairs of edges that co-occur."""
    by_object = [0] * 54
    for i, (objects, _) in enumerate(rows):
        for j in bits(objects):
            by_object[j] |= 1 << i
    conflicts = []
    for objects, _ in rows:
        banned = 0
        for j in bits(objects):
            banned |= by_object[j]
        conflicts.append(banned)

    def visit(want, allow, pairs):
        if not want:
            yield pairs
            return
        choices = min((by_object[j] & allow for j in bits(want)), key=int.bit_count)
        for i in bits(choices):
            objects, extra = rows[i]
            yield from visit(want ^ objects, allow & ~conflicts[i], pairs | extra)

    yield from visit((1 << 54) - 1, (1 << len(rows)) - 1, 0)


def four_lists(chart):
    return [set(projections(list(candidates(chart, s))))
            for s in [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]]


def compatible(lists, used=0):
    if not lists:
        return True
    return any(compatible(lists[1:], used | m) for m in lists[0] if not used & m)
