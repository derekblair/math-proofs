#!/usr/bin/env python3
"""Enumerate one full group orbit for each present correction orbit."""
from collections import Counter
from pathlib import Path
import runpy
import sys

aut = runpy.run_path(sys.argv[1])["aut"]
data=list(map(int,sys.argv[4:]))
points=[0,1,2,4,8,16,32,64,*data[::2]]
signs=[1]*8+data[1::2]
G=aut(points,signs)
assert G
source=Path(sys.argv[2])
K=Counter()
for line in source.read_text().splitlines():
    if not line.startswith("BUDGET "):
        continue
    _,pair,_,_,size,*terms=line.split()
    assert pair=="p=0"
    X=tuple(sorted(int(v.split(":")[0]) for v in terms))
    assert len(X)==int(size.split("=")[1]) and len(X)==len(set(X))
    K[X]+=1
pending=set(K)
rows={}
hist=Counter()
for X in sorted(K):
    if X not in pending:
        continue
    orbit={tuple(sorted(F[x] for x in X)) for F in G}
    present=orbit & K.keys()
    assert X in present and present <= pending
    pending.difference_update(present)
    Y=min(orbit)
    assert Y not in rows
    rows[Y]=X
    hist[sum(K[P] for P in present)]+=1
assert not pending
print("retained",sum(K.values()),"distinct",len(K),"automorphisms",len(G),"orbits",len(rows))
print("orbit-size histogram",sorted(hist.items()))
Path(sys.argv[3]).write_text("".join(" ".join(map(str,rows[Y]))+"\n" for Y in sorted(rows)))
