"""Compare independently partitioned runs of chart 21/k10 at identical residues."""
from pathlib import Path

dir = Path("k10-12/results")
total = [0,0,0]
count = 0
for h in range(32):
    a = dir / f"21-10-{h}-32-m31-phase-table.log"
    b = dir / f"21-10-{h}-32-m31-orbit-mask.log"
    if not b.exists():
        continue
    al = a.read_bytes().splitlines()
    bl = b.read_bytes().splitlines()
    assert al == bl, (h, a, b)
    assert len(bl)==3, (h, b)
    pairs = int(bl[0].split()[3])
    calls, live = [int(bl[2].split()[i]) for i in (6,8)]
    assert live==0
    total[0] += pairs
    total[1] += calls
    total[2] += live
    count += 1
    print(h,pairs,calls,live)
print("matched residues",count,"of 32")
print("terminal pairs, calls, lives",*total)
