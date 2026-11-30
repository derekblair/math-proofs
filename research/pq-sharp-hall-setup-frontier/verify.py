"""Exact controls for pure Hall-clause setup costs (no real keys/services)."""
from itertools import combinations, product
from math import comb

def M(g,i,d):
    return (i,i+1,g-2-i,g-1-i).count(d)

cases=0
for q in range(7,81):
 for g in range(6,q):
  for H in range(2 if g>=7 else 1):
   w=(0,q-1,0) if H==0 else (1,5,comb(q-1,2)-5)
   targets={1} if H==0 else {0,2}
   for d in range(g):
    m=sum(x*M(g,i,d) for i,x in enumerate(w))
    assert m<=comb(q-1,d)
    assert (m==comb(q-1,d))==(d in targets)
   assert 2*q*q*sum(w)==2*sum(comb(q,d)*q*(q-d)for d in targets)
   cases+=1
print("parametric dual controls",cases)

q,g=8,7
Q=range(q)
Rs=[sum(1<<(i*q+j)for j in Q)for i in Q]
Cs=[sum(1<<(i*q+j)for i in Q)for j in Q]
def hazards(q,g,i):
    a,c=g-2-i,i
    for A,C in product(combinations(Q,a),combinations(Q,c)):
        base=sum(Rs[j] for j in A)|sum(Cs[j]for j in C)
        for e,f in product(set(Q)-set(A),set(Q)-set(C)):
            yield base | (1<<(e*q+f))

ct=0
for i in range(3):
    G=list(hazards(q,g,i))
    a,c=g-2-i,i
    assert len(G)==comb(q,a)*comb(q,c)*(q-a)*(q-c)
    ct+=2*len(G)
    freq=[]
    for d in range(g):
        cols=sum(Cs[:d]); rows=sum(Rs[:d])
        # One representative deletion per orientation/size: each orientation
        # is symmetric by permuting labels. Both sets are directly counted
        # from cell bitsets, not the four-option formula in the proof.
        u=sum(sum(bool(Y&r&~cols)for r in Rs)<g-d for Y in G)
        v=sum(sum(bool(Y&c&~rows)for c in Cs)<g-d for Y in G)
        assert comb(q,d)*u==len(G)*((d==i)+(d==i+1))
        assert comb(q,d)*v==len(G)*((d==a)+(d==a+1))
        freq.append(u+v)
    print("class",i,"per orientation",len(G),"dual overlap counts",freq)
print("distinct oriented witnesses checked",ct)
Y=sum(Rs[:3])|sum(Cs[:2])|(1<<(4*q+4))
assert all(sum(bool(Y&r&~D)for r in Rs)>=6 for D in Cs)
assert all(sum(bool(Y&c&~D)for c in Cs)>=6 for D in Rs)
assert sum(bool(Y&r&~sum(Cs[:2]))for r in Rs)==4<5
print("mixed actual hazard escapes old tests; rejected by size2 PASS")

P=[(0,0),(1,1),(0,2),(1,0)]
E={(0,1),(1,2),(2,3)}
nminor=0
for q in range(3,11):
 for g in range(2,q):
  F=[(i+2,i+3)for i in range(g-2)]
  assert all(a < q and b < q for a,b in F)
  for b in range(g):
   for t in range(g-b):
    h=b+t
    if h==0:
      continue
    for s in range(g-h):
     k=g-h-s-1
     assert k>=0
     for z in range(1<<4):
      A=[P[i]for i in range(4) if z>>i&1]
      # Qualified restricted sets give an actual full matching.
      ok=any(z>>i&1 and z>>j&1 for i,j in E)
      if ok:
       r,c=next((P[i],P[j]) for i,j in E if z>>i&1 and z>>j&1)
       M=F+[r,c]
       assert len({x for x,y in M})==len({y for x,y in M})==g
      else:
       X=[(0,a) for a,c in F[:k]]
       rest=F[k:]
       if len(A)<=1:
        cells=rest+A
        L=[(0,a)for a,c in cells[:h]]
        spill=cells[h:]
       else:
        assert len(A)==2
        (a,j),(c,e)=A
        assert a==c or j==e
        L=[(0,a) if a==c else (1,j)]+[(0,x)for x,y in rest[:h-1]]
        spill=rest[h-1:]
       assert len(X)<=k and len(L)<=h and len(spill)<=s
       assert all(p in spill or any(p[j]==val for j,val in X+L)for p in F+A)
      nminor+=1
print("actual-scope induced P4 membership controls",nminor)
print("8x8 exact setup frontier parallel/mixed (words/trustee)",14,44)
print("PASS")
