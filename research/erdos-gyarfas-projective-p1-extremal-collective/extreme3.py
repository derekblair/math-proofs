from itertools import combinations_with_replacement
from ring import *
I=((0,0),(1,2),(2,6),(3,6),(3,14),(5,14))
active=(1,3,5)
C0=[x for x in J if all(e%2 for e in x[-1])]
L=[]
for S in product(*(tuple(states(arcs[i][2]))for i in active)):
 M=dict(zip(active,S))
 sh={j:z for i,r in M.items() for j,z in ((i,r[1]),((i+1)%6,r[2]))}
 if all(ok(l+sum(M[i][0]for i in e),k+sum(sh.get(q,0)for q in v)+sum(M[i][3]for i in e))for l,k,v,e in C0):
  L.append((M,sh))
assert len(L)==131
T=[(M,sh)for M,sh in L if all(r[-1]!=5 for r in M.values())]
assert len(T)==14
# Rotations by two preserve the marked-block ring; test double arc 0.
i=0
C=[x for x in J if all(e%2 or e==i for e in x[-1])]
for d in range(8,14):
 S=[]
 for M,sh in T:
  for pr in combinations_with_replacement(range(6),d-5):
   lo=sum(I[x][0]for x in pr);hi=sum(I[x][1]for x in pr)
   if all(not any(low<=s<=high for s in BAD) for l,k,v,e in C for low,high in [(l+k+sum(sh[q]for q in v)+sum((d-4+lo) if j==i else(M[j][0]+M[j][3]) for j in e),l+2*k+2*sum(sh[q]for q in v)+sum((d-4+hi) if j==i else M[j][0]+2*M[j][3] for j in e))]):
    S.append((tuple(M[j][-1]for j in active),sh[0],sh[1],pr))
 if d<13:assert not S
 else:assert S==[((6,6,6),0,0,(0,)*8),((7,7,7),0,0,(0,)*8)]
 print('size-three extreme donor',d,S,flush=True)
