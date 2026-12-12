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
for k in (2,3,4):
 T(k+2,[(i,i+1) for i in range(k)]+[(0,k+1)])
