"""Literal orientable control for the same graph after relaxing the square."""
from collections import Counter
import json
from pathlib import Path
J=json.loads(Path(__file__).with_name('fixture.json').read_text())
def arcs(C):return list(zip(C,C[1:]+C[:1]))
O=[tuple(e)for e in J['tree']]+arcs(J['prescribed'][3])
full=O+[e for C in J['prescribed'][:3] for e in arcs(C)]
D=[x for e in O for x in (e,e[::-1])]
rows=[[0,10,43,21,28,41,49,47,53,30,3],[1,4,24,7,46,32,31,51,40,39,15],[2,33,48,50,52,6,23,18,42,45,5],[8,26,38,29],[9,20,19,13,16,35],[11,14,27,34,37,12,22,25,44],[17,36]]
C=[]
for r in rows:
 P=[]
 for a,b in map(D.__getitem__,r):
  if P and P[-1]!=a:P.append(a)
  if not P:P=[a]
  P.append(b)
 if P[-1]==P[0]:P.pop()
 C.append(P)
cur=Counter(e for P in C for e in arcs(P))
for P in J['prescribed'][:3]:
 d=next(R for R in (P,P[::-1])if all(cur[e]==0 for e in arcs(R)))
 C.append(d)
assert all(len(p)>=3 and len(p)==len(set(p))for p in C)
assert Counter(e for P in C for e in arcs(P))==Counter(e for f in full for e in (f,f[::-1]))
assert all(any(set(arcs(P))in (set(arcs(R)),set(arcs(R[::-1])))for R in C)for P in J['prescribed'][:3])
assert all(set(arcs(J['prescribed'][3]))not in (set(arcs(R)),set(arcs(R[::-1])))for R in C)
print('literal orientable control containing all prescribed triangles but not prescribed square:', C)
