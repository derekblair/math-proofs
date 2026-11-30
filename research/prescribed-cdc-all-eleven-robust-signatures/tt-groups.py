from itertools import combinations,permutations
E=list(combinations(range(5),2))
P=[tuple(E.index(tuple(sorted((p[a],p[b])))) for a,b in E)
   for p in permutations(range(5))]
S=set()
for L in combinations(range(10),4):
    a,b,c,d=L
    for (i,j),(k,l) in (((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))):
        S.add(min(tuple(sorted((tuple(sorted((p[i],p[j]))),tuple(sorted((p[k],p[l]))))))
                  for p in P))
assert len(S)==11
for g in sorted(S):print(*g[0],*g[1])
