"""Compare the independent physical receipts with the complete loop-(4,2) roster.

Usage: python3 join-loop42.py CENSUS.log same.log split.log opposite.log
                             adjacent.log distance-two.log
"""
import ast
from pathlib import Path
import sys

assert len(sys.argv) == 7
census, *paths = map(Path, sys.argv[1:])
seen = {}
expected = [(2, 296), (7, 792), (11, 1580), (8, 1756), (10, 3600)]
for i, (path, target) in enumerate(zip(paths, expected)):
    loc = {}
    for line in path.read_text().splitlines():
        k, shape, free, histogram = line.split(" ", 3)
        k, shape, free = int(k), int(shape), int(free)
        assert shape == int(i < 2) and k not in seen and k not in loc
        assert free == ast.literal_eval(histogram).get(1, 0)
        loc[k] = free
    assert (len(loc), sum(loc.values())) == target
    seen.update(loc)

primary = {}
for line in census.read_text().splitlines():
    if " (2, 4) " in line:
        lhs, rhs = line.split(" (2, 4) ")
        k = int(lhs.split()[0])
        assert k not in primary
        primary[k] = ast.literal_eval(rhs).get(1, 0)
assert primary == seen and len(seen) == 38 and sum(seen.values()) == 8024
print("38 disjoint skeletons; 8024 free representatives across both projected shapes")
