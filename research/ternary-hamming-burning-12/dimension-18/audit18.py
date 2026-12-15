"""Cross-check every triple profile and the full-distinct fourth/fifth extremes."""
from math import comb
from pathlib import Path
import json
from h18_slice import maxprofile, mult

rows = {tuple(p): x for p, x in json.loads(Path("H18-TRIPLES.json").read_text())}
core = {}
for line in Path("REPLAY.log").read_text().splitlines():
    a = line.split()
    if len(a) != 12 or a[9:11] != ["special", "reps"]:
        continue
    p = tuple(map(int,a[:5]))
    assert p not in core
    x, y, z, gap = map(int,a[5:9])
    assert x == rows[p] and gap == x-y-z
    core[p] = (x,y,z,gap)
assert len(rows) == 1443 == len(core)
assert set(rows) == set(core)
tail = sum((8-i)*comb(18,i)*2**i for i in range(8))
assert min(v[3] for v in core.values()) == 11653056 > tail == 7504604
p = (0,0,0,0,18)
m = (5,6,7)
peaks, hist = maxprofile(m)
assert core[p][:3] == (mult(m), peaks[9], peaks[10])
print("1443 independently evaluated triple profiles agree; full-distinct exact maxima agree; smallest residue 11653056 > tail 7504604.")
