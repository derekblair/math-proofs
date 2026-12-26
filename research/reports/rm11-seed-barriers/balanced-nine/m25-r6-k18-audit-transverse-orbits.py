"""Independently audit complete orbit coverage on transverse inactive supports."""
from itertools import combinations, permutations
from pathlib import Path
from sys import argv

def char(x, y):
    return 1 - 2 * ((x & y).bit_count() % 2)

def span(b):
    a = [0]
    for v in b:
        a += [v ^ x for x in a]
    return a

base, directory = map(Path, argv[1:])
_, *data = base.read_text().split()
F, A = [list(map(int, data))[i:i+64] for i in (0, 64)]
site = [y for y in range(64) if A[y] % 3]
basis = next(b for b in combinations(site, 6) if len(set(span(b))) == 64)
source = span(basis)
good_duals = []
for target in permutations(site, 6):
    if any(A[x] != A[y] for x, y in zip(basis, target)):
        continue
    image = span(target)
    if len(set(image)) != 64 or any(A[x] != A[y] for x, y in zip(source, image)):
        continue
    # Character permutation: L^T(x) is the dual of the map L on frequencies.
    primal = tuple(next(z for z in range(64)
                        if all(char(z, a) == char(x, b) for a, b in zip(basis, target)))
                   for x in range(64))
    assert sorted(primal) == list(range(64)) and all(F[x] == F[primal[x]] for x in range(64))
    good_duals.append(primal)
assert len(good_duals) == len(set(good_duals)) == 144
for p in (13, 15):
    pack = []
    for ext in ('tsv', 'orbit.tsv'):
        rows = [tuple(map(int, l.split())) for l in (directory/f'inactive-{p}.{ext}').read_text().splitlines()]
        bucket = {}
        for v in rows:
            inv = [sum(char(x, y)*a for y, a in enumerate(v)) for x in range(64)]
            points = tuple(x for x, a in enumerate(inv) if a)
            assert len(points) == 18 - p and all(inv[x] == 64*F[x] for x in points)
            key = min(tuple(sorted(g[x] for x in points)) for g in good_duals)
            bucket.setdefault(key, set()).add(v)
        assert sum(map(len, bucket.values())) == len(rows)
        pack.append(bucket)
    full, reps = pack
    assert full.keys() == reps.keys()
    for key, vals in reps.items():
        assert len(vals) == 1 and vals <= full[key]
        # Check the entire lifted orbit, not only canonical key agreement.
        orbit = set()
        for g in good_duals:
            orbit.add(tuple(sum(F[g[x]]*char(g[x], y) for x in key) for y in range(64)))
        assert orbit == full[key]
    print(f'independent orbit coverage p={p} group={len(good_duals)} raw={sum(map(len, full.values()))} reps={len(reps)}')
