from itertools import permutations,combinations
def T(n,arcs):
 E=list(combinations(range(n),2));ind={e:j for j,e in enumerate(E)}
 A=set()
 V=set(z for e in arcs for z in e)
 for p in permutations(range(n),len(V)):
  P=Q=0
  for a,b in arcs:
   a,b=p[a],p[b]
   if a<b:P|=1<<ind[a,b]
   else:Q|=1<<ind[b,a]
  A.add((P,Q))
 bad=[]
 for m in range(1<<len(E)):
  if not any(m&P==P and not(m&Q) for P,Q in A):
   bad.append(m)
 assert not bad
 print(n,arcs,'bad',len(bad),bad[:4],flush=True)
T(5,[(0,1),(0,4),(1,2),(2,3)])
for a,b in ((1,3),(3,1)):
 T(4,[(0,1),(0,2),(a,b)])
for a,b in ((1,3),(3,1)):
 T(5,[(0,1),(0,4),(1,2),(a,b)])
