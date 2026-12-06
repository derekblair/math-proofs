"""Exact certificate tests for scoped Hall sharing; no keys or services."""
from itertools import combinations, permutations, product
from collections import Counter
from math import comb, factorial

q=8
Q=list(range(q))
R=[sum(1<<(i*q+j) for j in Q) for i in Q]
C=[sum(1<<(i*q+j) for i in Q) for j in Q]
U=(1<<(q*q))-1
LC=R+C
th=6
def rejects(X):
    return [j for j,D in enumerate(C) if sum(bool(X&r&~D) for r in R)<th]+[
        q+i for i,D in enumerate(R) if sum(bool(X&c&~D) for c in C)<th]
safe=0
profiles=[sum(1<<i for i in I)for I in combinations(Q,7)]
for I in combinations(Q,7):
 for J in combinations(Q,7):
  for w in permutations(J):
   # Compute active line sets after each deletion independently
   # of the hazard checker. Rookhood means distinct endpoints.
   points=list(zip(I,w))
   assert min(len({i for i,j in points if j!=d}) for d in Q)==th
   assert min(len({j for i,j in points if i!=d}) for d in Q)==th
   safe+=1
assert safe==322560
haz=0
for L in [R,C]:
 for K in combinations(L,4):
  X=sum(K)
  for B in LC:
   for E in [0]+[1<<e for e in range(64)]:
    assert rejects(X|B|E)
    haz+=1
assert haz==145600
# Every single deletion is necessary within the AND clause architecture.
for i in Q:
 assert rejects(sum(R[:4])|C[i])==[i]
 assert rejects(sum(C[:4])|R[i])==[q+i]
bad=sum(R[:3])|sum(C[:3])
assert not rejects(bad)  # Unqualified for true rook matching (six-line cover).
print("8x8 literal grants",safe,"hazard schedules",haz,"necessary clauses",2*q,
    "known false positive accepted",bad)
print("compact pieces per trustee",2*(q-1),"old exact CNF",comb(2*q-2,6))

# Independently check every mixed spill extension small graph.
ncheck=0
q=4
U=(1<<(q*q))-1
R=[sum(1<<(i*q+j)for j in range(q))for i in range(q)]
C=[sum(1<<(i*q+j)for i in range(q))for j in range(q)]
def pack(X):
 return __import__("functools").reduce(int.__or__,X,0)
for g in range(1,q+1):
 for B in range(g):
  for s in range(g):
   T=set(range(B,-1,-s-1))
   for c in range(min(B,g-s-1)+1):
    for I in combinations(range(q),g-s-1-c):
     for J in combinations(range(q),c):
      X=pack([R[i]for i in I]+[C[j] for j in J])
      for e in range(s+1):
       for E in combinations([1<<k for k in range(q*q) if not X>>k&1],e):
        Y=X|sum(E)
        assert any(sum(bool(Y&r&~D)for r in R)<g-ell
          for ell in T for D in (pack(Z) for Z in combinations(C,ell)))
        ncheck+=1
print("small arbitrary multi-cell-per-row spill witnesses",ncheck)

# Tiny independent entropy-minor fixtures: distinct-column pair graph
# after all g-2 complete rows are included as public context.
def pair(x,y):
 return x[0]!=y[0] and x[1]!=y[1]
P=[(0,0),(1,1),(0,2),(1,0)]
assert [tuple((a,b)) for a,b in combinations(range(4),2) if pair(P[a],P[b])]==[(0,1),(1,2),(2,3)]
for q in range(3,9):
 for g in range(2,q+1):
  for small in [P]:
   for z in range(1<<len(small)):
    edges=[small[i]for i in range(len(small))if z>>i&1]
    residual=any(pair(a,b)for a,b in combinations(edges,2))
    # Existence of g distinct columns in g distinct rows using interleaved
    # complete context rows and two non-context rows.
    rows=list(range(g-2))+[g-2,g-1]
    A=[set(range(q))for i in rows[:g-2]]+[
       {j for a,j in edges if a==i}for i in range(2)]
    # Exact row-DP tally (skip not needed to cover these g rows).
    vv={0}
    for J in A:
     vv={m|1<<j for m in vv for j in J if not m>>j&1}
    assert bool(vv)==residual
print("conditional P4 fixtures PASS")
print("PASS")
