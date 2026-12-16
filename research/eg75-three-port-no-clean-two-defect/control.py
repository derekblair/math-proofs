from collections import Counter
from itertools import combinations, product

same = lambda a,b: sum(x != y for x,y in zip(a,b))
triples = list(product(range(2),repeat=3))
counts=Counter()
for k in range(1,9):
 for S in combinations(triples,k):
  if all(same(a,b)<=1 for a,b in combinations(S,2)):
   assert any(all(x[i]==S[0][i] and x[j]==S[0][j] for x in S)
              for i,j in combinations(range(3),2))
   counts["hamming_families"]+=1
# One incoming tree incidence per branch from each exterior single using that branch.
pairs=((0,1),(0,2),(1,2))
for zero in pairs:
 for W,V in product(list(combinations(pairs,2)),repeat=2):
  c=sum(len(set(e)&set(zero)) for e in W+V)
  assert c+1<=7
  counts["double_deficit_checks"]+=1
# For 17 distinct nonfull ordinary lines with six exterior points,
# total exterior incidences is 17 or 18; only one possible double line.
for deg in product((2,3),repeat=6):
 if sum(deg)>=17:
  extra=sum(deg)-17
  assert extra in (0,1)
  good=sum(x==3 for x in deg)-2*extra
  assert good>=4 and (good==4 or extra==0)
  counts["exterior_profiles"]+=1
# Enumerate all signed endpoint labels and ordinary 0 counts.
for edges in (((0,1),(1,2)),((0,1),(2,3))):
 N=max(max(e) for e in edges)+1
 inc=[sum(i in e for e in edges) for i in range(N)]
 for C in product(range(2),repeat=N):
  B=sum(C)
  K=sum(a*b for a,b in zip(C,inc))
  b=sum(C[i]+C[j]==1 for i,j in edges)
  disjoint_all=(K==4 and B==4)
  Zmax=sum(c*((1 if disjoint_all else 3-t)) for c,t in zip(C,inc))
  for Z in range(Zmax+1):
   for p2 in range((12+K)//2+1):
    for p3 in range((12+K-2*p2)//3+1):
     for R in range(p2+1):
      upper=24+2*K+b-2*p2-6*p3
      lower=50-2*B-R-2*Z+(Z if disjoint_all else 0)
      assert upper<lower,(edges,C,Z,p2,p3,R)
      counts["port_gaps"]+=1
print(dict(counts))
