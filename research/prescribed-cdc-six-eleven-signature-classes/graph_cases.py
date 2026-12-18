from itertools import combinations,permutations
E=tuple(combinations(range(6),2))
PS=tuple(permutations(range(6)))
def can(S):
 return min(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in S)) for p in PS)
C={can(S) for S in combinations(E,4)}
A=[];B=[];X=[]
for S in sorted(C):
 d=[sum(v in e for e in S) for v in range(6)]
 if max(d)==3:
  A.append(S);continue
 if any(d[v]==2 and sum(len(set(a)&set(b)) for a,b in combinations([e for e in S if v not in e],2))==0 for v in range(6)):
  B.append(S);continue
 X.append(S)
assert len(C)==9 and (len(A),len(B),len(X))==(3,3,3)
print('missing-four shape counts', len(C),'degree3',len(A),'degree2 with disjoint remainder',len(B))
print('residual:',X)
