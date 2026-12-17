from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, prod
import json
from pathlib import Path
P=Path
minmax=json.loads(P("MINMAX.log").read_text())
rows=[json.loads(s) for i in (1,2) for s in P(f"FOLD-{i}.log").read_text().splitlines()]
assert minmax["count"]==480 and minmax["yes"]==220 and minmax["prefix"]==105840 and minmax["residueShapes"]==7
assert len(rows)==len({r["id"] for r in rows})==len(minmax["hard"])==260
assert [r["id"] for r in rows]==[r[0] for r in minmax["hard"]]
for r in rows:
 assert r["pass"] and sum(map(int,r["bad"]))==int(r["mass"])<int(r["cap"])
shapes=[s for s in combinations_with_replacement(range(2,30),5) if sum(s)==37]
def count(s):
 return (9*8*7*6*5)//prod(factorial(m) for m in Counter(s).values())
hard={r["id"] for r in rows}
assert len(shapes)==480
assert sum(map(count,shapes))==3964590
assert sum(count(s) for s in shapes if "+".join(map(str,s)) not in hard)==1862280
print("prefix=105840 exact-residual=260/260 scope=480/480 labelled=3964590")
