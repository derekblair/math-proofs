#!/usr/bin/env python3
from itertools import product
import palette as p
R=p.row; hit=p.hit
big={x for x,(d,m) in p.types.items() if d>=7}
D=lambda a:{x for x,t in R(a).items() if 2 in t}
M=lambda a:{x for x,t in R(a).items() if 1 in t}
assert D("P4")=={"N3"}
assert D("P5")==set(R("P5"))=={"B4","O3","N2","N3"}<=big
for x in ("H3","B2"):
    assert D(x)-{"N8"}=={"N3"}
    assert M(x)=={"P1","B4","O3","N2","N3"}
    for n in ("N2","N3"):
        assert "P1" not in R(n)
assert {x for x,t in R("B2").items() if 0 in t and 0 in R("P1").get(x,())}=={"P0","H0"}
low={"P0","P1","H0"}
assert all("H4" not in R(a) for a in low)
assert all(not (set(R(a))&low) for a in ("B3","B4","O3"))
assert "H4" not in R("B0")
assert "B0" not in R("N1")
assert "N0" not in R("N0")
assert R("N1").get("P1")== (1,)
assert all(x not in M("N1") for x in ("P0","H0"))
assert hit(9+5+6-6,1) and hit(9+7+6-6,0) and hit(9+7+5-6,1)
assert hit(9+5+6-4,0) and hit(9+5+5-4,1)
assert set(R("N0"))&{"O1","O2","O3"}=={"O2","O3"}
assert "H0" not in R("O2") and R("O2").get("P1")== (1,)
assert R("N0").get("O2")== (0,)
# Explicit isolated N1 seat logic (one arbitrary large seat X, not assumed capable
# of any particular endpoint marking). Seats 0 and 1 carry the unique N1 mark.
for large_pos in range(-1,9):
    for labels in product("AHP",repeat=9-1*(large_pos>=0)):
        row=list(labels)
        if large_pos>=0:row.insert(large_pos,"X")
        if any((i in (0,1))!=(v in "PX" and (v=="P" or i in (0,1)))
               for i,v in enumerate(row)):
            continue
        ok=True
        for i,a in enumerate(row):
            j=(i+1)%9; b=row[j]
            if "X" in (a,b):continue
            if a==b=="A" or {a,b}=={"A","H"}:ok=False
            if {a,b}=={"P","H"}:ok=False
        assert not ok
print("One-large-nonagon palette transfers, N1 seat exhaustion, and boundary widths passed")
