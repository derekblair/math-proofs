"""Count all profiles and orbits of (7,19,37), without inventory restrictions.

This is a scope check, independent of the checked groups. The order of the
two triple labels is immaterial here. Equal triples are allowed.
"""
from itertools import chain, combinations, combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gen_cover import MARKS, PAIRS, PERMS, enumerate_pairs, mask, sorted_vectors


def count(v):
    # Once group sizes are sorted, only permutations preserving them remain.
    maps = [{mask(t): mask(f[a] for a in t)
             for r in (2, 3, 4) for t in combinations(MARKS, r)}
            for f in PERMS if tuple(v[a] for a in f) == v]
    seen = set()
    classes = profiles = 0
    doubles = combinations_with_replacement(combinations(MARKS, 3), 2)
    for labels in chain(doubles, ((q,) for q in combinations(MARKS, 4))):
        for i in MARKS:
            degrees = [6 + (a == i) - v[a] - sum(a in t for t in labels) for a in MARKS]
            for ms in enumerate_pairs(degrees):
                key = tuple(sorted([mask(t) for t in labels] +
                                   [mask(p) for p, m in zip(PAIRS, ms) for _ in range(m)]))
                profiles += 1
                if key not in seen:
                    classes += 1
                    seen.update(tuple(sorted(f[x] for x in key)) for f in maps)
    assert profiles == len(seen)
    return classes, profiles


if __name__ == "__main__":
    totals = []
    for vector in sorted_vectors(19):
        totals.append(count(vector))
        print(vector, *totals[-1], flush=True)
    assert tuple(map(sum, zip(*totals))) == (15647, 250683)
