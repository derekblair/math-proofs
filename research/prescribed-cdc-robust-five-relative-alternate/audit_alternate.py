from collections import Counter
from pathlib import Path

base = Path("../prescribed-cdc-robust-five-relative")
primary = [tuple(l.split()[:12]) for l in (base/"RELATIVE-GHOSTS.txt").read_text().splitlines()]
rows = [l.split() for l in Path("ALT-RELATIVE-GHOSTS.txt").read_text().splitlines()]
assert len(rows) == len(primary) == 26
assert Counter(tuple(r[:12]) for r in rows) == Counter(primary)
for row in rows:
    a=list(map(lambda x:int(x,16),row))
    assert len(a)==76 and all(0<=v<=4 for v in a[12:])
    assert all(a[12+m]+a[44+m]>=4 for m in range(1,31))
line=Path("ALT-RELATIVE.log").read_text().splitlines()[-1]
assert line=="FINISHED alternate relative thin 3796 birth 48011 joins 628544295 robust 15279955 nonfull 673 missing palette 30 allowed 26 outside 0"
print("26 exact profile and palette-hole row matches; all 30 alternate cut sums audited.")
