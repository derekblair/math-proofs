"""Exact diagnostic: the one-direction support relaxation is insufficient."""
from fractions import Fraction as F
from verify4 import upper
from itertools import combinations
b=(((1,-1,1,-1),),((-1,0,0,1),(0,1,-1,-1),(0,1,-1,0)))
s=(-1,-1,0,0,-1,-1)
w=[F(k,1839)for k in (606,325,4,6,9,411,273,197)]
B=upper(b,s)
assert B is not None and len(B)==len(w)
assert sum(w)==F(1831,1839) and min(w)==(1-sum(w))/2
assert all(sum(x*y for x,y in zip(row,w))>=1 for row in B)
for k in range(1,len(w)):
 for U in combinations(range(len(w)),k):
  assert any(sum((1 if j in U else B[i][j])*w[j]for j in range(len(w)))>=1 for i in U)
print('exact forward support relaxation survivor 1831/1839 (not graph data)')
R=upper(tuple(tuple(tuple(-x for x in t)for t in c)for c in b),tuple(-x for x in s))
U=(5,7)
choices=sorted({tuple(1 if j in U else u for j,u in enumerate(R[i]))for i in U})
vecs=(
 ('29/191','0','17/191','36/191','104/573','54/191','0','0','29/191'),
 ('27/101','20/101','20/303','21/101','0','0','0','40/909','74/303'),
)
for row,us in zip(choices,vecs,strict=True):
 y=list(map(F,us)); RR=R+[row]
 assert len(y)==len(RR) and min(y)>=0 and sum(y)>=1
 assert all(sum(k*r[j]for k,r in zip(y,RR))<=1 for j in range(len(R)))
print('exact reverse support duals close both choices of union {5,7}')
