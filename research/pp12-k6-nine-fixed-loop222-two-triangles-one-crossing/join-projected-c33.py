"""Compare all independent two-triangle receipts to the complete f=9 census.

Pass: CENSUS.log all-loop.log loop42-same.log loop42-split.log
      loop222-one.log loop222-three.log
"""
import ast
from pathlib import Path
import sys

assert len(sys.argv) == 7
expected = [(2, 26), (2, 296), (7, 792), (14, 2940), (28, 2555)]
census, *paths = map(Path, sys.argv[1:])
seen = {}
for path, target in zip(paths, expected):
    local = {}
    for line in path.read_text().splitlines():
        k, shape, free, hist = line.split(' ', 3)
        k, shape, free = int(k), int(shape), int(free)
        if shape != 1:
            continue
        assert k not in local and k not in seen
        assert free == ast.literal_eval(hist).get(1, 0)
        local[k] = free
    assert (len(local), sum(local.values())) == target
    seen.update(local)
primary = {}
for line in census.read_text().splitlines():
    p = line.split(' ', 4)
    if len(p) == 5 and p[0].isdigit() and p[1] == '1':
        k = int(p[0])
        assert k not in primary
        primary[k] = ast.literal_eval('{' + p[4].split('{', 1)[1]).get(1, 0)
assert primary == seen and len(seen) == 53 and sum(seen.values()) == 6609
print('53 exact disjoint skeletons, 6609 free representatives across projected C3+C3')
