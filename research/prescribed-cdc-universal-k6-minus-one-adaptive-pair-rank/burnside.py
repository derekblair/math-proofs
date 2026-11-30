"""Independent Burnside check of the complete labelled placement quotient."""
from itertools import combinations, permutations, product
from collections import Counter

edges = tuple((i, j) for i in range(6) for j in range(i + 1, 6) if (i, j) != (0, 1))

def block(e, f, mode):
    return (None, frozenset((e, f))) if mode == 0 else (
        (e, frozenset((e, f))) if mode == 1 else (f, frozenset((e, f))))

def edge_map(e, p):
    return tuple(sorted((p[e[0]], p[e[1]])))

def block_map(b, p):
    tag, pair = b
    return (None if tag is None else edge_map(tag, p),
            frozenset(edge_map(e, p) for e in pair))

cases = set()
for a, b, c, d in combinations(edges, 4):
    for (e, f), (g, h) in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))):
        for i, j in product(range(3), repeat=2):
            cases.add(frozenset((block(e, f, i), block(g, h, j))))
assert len(cases) == 27027
totals = Counter()
for p in (a + b for a in permutations((0,1)) for b in permutations(range(2,6))):
    for c in cases:
        if c == frozenset(block_map(x, p) for x in c):
            totals[sum(a is not None for a, _ in c)] += 1
assert [totals[i] for i in range(3)] == [94*48, 297*48, 295*48]
print("Burnside orbits:", *(totals[i]//48 for i in range(3)))
