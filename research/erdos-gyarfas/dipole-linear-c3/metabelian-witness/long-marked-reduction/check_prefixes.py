"""Exact displacement profile of the existing local Schreier chart."""
import json
import sys
from itertools import combinations
from pathlib import Path

rows = json.loads(Path(sys.argv[1]).read_text())
assert len(rows) == 1246
seen = set()
for e, f, word, links in rows:
    assert (e, f) == (0, 0) and len(word) in (4, 8, 16, 32)
    x = y = 0
    pts = []
    for i, label in enumerate(word):
        assert label in (0, 1, 2)
        pts.append((i % 2, x, y))
        d = 1 - 2 * (i % 2)
        x += d * (label == 1)
        y += d * (label == 2)
    assert (x, y) == (0, 0)
    for (a, x, y), (b, u, v) in combinations(pts, 2):
        if a == b and (u, v) != (x, y):
            delta = (u-x, v-y)
            seen.add(max(delta, (-delta[0], -delta[1])))
assert len(seen) == 35
assert max(abs(a)+abs(b) for a, b in seen) == 7
assert max(abs(b) for a, b in seen) == 3
print('exact nonzero displacement classes up to sign:', len(seen))
print('maximum norm / second coordinate:', 7, 3)
