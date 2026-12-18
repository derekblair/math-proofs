from itertools import combinations,permutations
E=tuple(combinations(range(6),2))
PS=tuple(permutations(range(6)))
def can(S):
 return min(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in S)) for p in PS)
C={can(S) for S in combinations(E,5)}
B=[]
for S in sorted(C):
 d=[sum(v in e for e in S) for v in range(6)]
 for v in range(6):
  if d[v]!=3:continue
  U,V=(e for e in S if v not in e)
  if set(U)&set(V):continue
  B.append(S);break
assert len(C)==15 and len(B)==3
print('missing-five shape counts',len(C),'type covered',len(B),B)
