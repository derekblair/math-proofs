"""Independent audit of the terminal manifest, not of enumeration soundness."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import json
import sys

root = Path(sys.argv[1])
jobs = [tuple(map(int, row.split())) for row in (root / "local.jobs").read_text().splitlines()]
assert len(jobs) == len({(j,k) for j,k,w in jobs}) == 167
groups = defaultdict(dict)
methods = ["m31-packed-cache", "m31-right-xor-gate", "m31-orbit-mask",
           "m31-phase-table", "m31-right-three-planes"]
for f in (root / "results").glob("*.log"):
    j,k,h,n,method = f.stem.split("-", 4)
    j,k,h,n = map(int, (j,k,h,n))
    assert n > 0 and n & (n-1) == 0 and n <= 128 and 0 <= h < n
    assert method in methods, f
    groups[j,k,n,method][h] = f

def read(p):
    raw = p.read_bytes()
    lines = raw.decode("ascii").splitlines()
    assert len(lines) >= 3 and lines[0].split()[0] == "terminal", p
    a = list(map(int, lines[0].split()[1:]))
    assert len(a) == 7, p
    b = lines[1].split()
    assert len(b) == 9 and b[0] == "terminal", p
    assert b[1::2] == ["sym", "rows", "capacity", "orbits"], p
    c = lines[-1].split()
    assert c[:4] == ["terminal", "12", "0", "rows"] and c[5::2] == ["tests", "live"], p
    n,t,l = map(int, c[4::2])
    assert a[2] >= a[3] >= a[4] >= a[5] >= a[6] == int(b[4]), p
    assert a[6] >= int(b[6]) >= int(b[8]) == n and t >= l == len(lines)-3, p
    assert all(x.startswith("mean 12 ") for x in lines[2:-1]), p
    return a[2], t, l, sha256(raw).hexdigest()

out = defaultdict(lambda: [0,0,0,0,0])
missing = []
hexdigest = sha256()
for j,k,w in jobs:
    src = (root / f"rep-11-7-{j}.base").read_text().split()
    assert src[0] == "rep" and len(src) >= 129, (j,k)
    vals = list(map(int, src[1:129]))
    assert sum(v != 0 for v in vals) == w
    exceptional = sum(sum((-1)**((x&u).bit_count()%2)*v
                          for x,v in enumerate(vals))%3 != 0 for u in range(128))
    assert exceptional == 11
    complete = []
    for (jj,kk,n,method), part in groups.items():
        if (jj,kk) != (j,k) or sorted(part) != list(range(n)):
            continue
        values = [read(part[h]) for h in range(n)]
        totals = [sum(row[i] for row in values) for i in range(3)]
        complete.append((n, methods.index(method), totals, values))
    out[k][0] += 1
    if not complete:
        missing.append([j,k,w])
        continue
    n, methodid, (pairs, tests, live), values = min(complete)
    for _, _, (alt_pairs, _, alt_live), _ in complete:
        assert pairs == alt_pairs and (live == 0) == (alt_live == 0), (j,k)
    out[k][1] += 1
    out[k][2] += pairs
    out[k][3] += tests
    out[k][4] += live
    for h, (_, _, _, digest) in enumerate(values):
        hexdigest.update(f"{j} {k} {w} {n} {methods[methodid]} {h} {digest}\n".encode())
print(json.dumps({"columns":["jobs","closed","nominal_pairs","mean_calls","live"],
                  "bands":out,"missing":missing,"selected_manifest_sha256":hexdigest.hexdigest()},
                 sort_keys=True))
