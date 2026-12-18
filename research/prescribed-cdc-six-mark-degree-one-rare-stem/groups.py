from itertools import combinations,permutations
import sys
E=list(combinations(range(5),2)); E.remove((0,1))
P=[tuple(E.index(tuple(sorted((p[a],p[b])))) for a,b in E)
   for p in permutations(range(5)) if {p[0],p[1]}=={0,1}]
k=int(sys.argv[1])
S=set()
for g in combinations(list(combinations(range(9),2)),k):
    if len(set(x for a in g for x in a))!=2*k:continue
    S.add(min(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in g)) for p in P))
assert len(S)=={2:42,3:125}[k]
for row in sorted(S):print(*(i for a in row for i in a))
