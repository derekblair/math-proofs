from itertools import product
from pathlib import Path
import sys
P=Path(sys.argv[1])
records=set()
for line in P.read_text().splitlines():
    if ':' not in line: continue
    ns=list(map(int,line.split(':')[0].split()))
    # region, three leaf types, 3 center endpoint counts, pair count, rim lengths
    records.add(tuple(ns[1:8]))
    assert ns[0]==1 and ns[8:] in ([7,11],[9,9])
want=set()
for ty in product((1,2),repeat=4):
    for r in product((0,1),repeat=4):
        if sum(r)!=2:continue
        for other in product((0,1),repeat=2):
            if not all((ty[a],ty[b],ty[c],r[a],r[b],r[c],other[i]) in records
                       for i,(a,b) in enumerate(((0,1),(2,3)))
                       for c in set(range(4))-{a,b}):continue
            want.add((ty,r,other))
assert len(want)==4
assert all({ty[0],ty[1]}=={1,2}=={ty[2],ty[3]} and r==tuple(int(x==2) for x in ty)
           and other==(0,0) for ty,r,other in want)
print("Exactly four leaf labelings survive the four induced-subpatch tests; all are the same bowtie up to swaps")
