from itertools import combinations,permutations
E=list(combinations(range(5),2))
P=[tuple(E.index(tuple(sorted((p[a],p[b])))) for a,b in E)
   for p in permutations(range(5))]
G=list(combinations(range(10),2))
S=set()
for g in combinations(G,3):
    if len(set(x for a in g for x in a))!=6:continue
    S.add(min(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in g)) for p in P))
assert len(S)==40
for row in sorted(S):print(*(i for a,b in row for i in (a,b,0,-1,0,0)))
