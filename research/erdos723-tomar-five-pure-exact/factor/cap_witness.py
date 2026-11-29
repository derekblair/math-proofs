# Independent Python replay on the literal candidate; do not infer multiplicities from C++.
from itertools import combinations
from pathlib import Path
import sys
rows=[tuple(map(int,x.split())) for x in Path(sys.argv[1]).read_text().splitlines()[1:131]]
E={tuple(sorted(q)):q for q in rows}
assert len(E)==130
J={}
for q in rows:
    assert len(set(q))==4
    for pair in combinations(sorted(q),2):
        assert pair not in J
        J[pair]=frozenset(q)
assert len(J)==780
def join(x,y):return J[min(x,y),max(x,y)]
sets=set()
for B in E.values():
    for v in range(40):
        if v in B:continue
        S=frozenset().union(*(join(v,u) for u in B))
        assert len(S)==13
        if all(join(x,y)<=S for x,y in combinations(S,2)):
            sets.add(S)
count,pair,match=max((len(A:=sorted(tuple(sorted(s)) for s in sets if frozenset(q)<=s)),q,A)
                    for q in E)
assert count>2
print(len(sets),"closed planes; overloaded line",pair,"lies in",count,"candidate planes")
for s in match:print(s)
