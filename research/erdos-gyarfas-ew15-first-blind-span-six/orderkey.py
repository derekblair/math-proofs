from itertools import accumulate
def ring(G):
 return tuple(x%15 for x in accumulate((0,)+G[:-1]))
def cyc(O):
 if not O:return ()
 assert len(O)==len(set(O))
 # Alternation and Jordan separation do not depend on orientation.
 p=O.index(min(O))
 R=O[p:]+O[:p]
 return min(R,R[:1]+R[:0:-1])
def visible(Q):
 return {y for a,r,_ in Q for y in (a,(a+r)%15)}
def transform(Q,O,j,mir=False):
 if mir:
  F=tuple(sorted(((j-a-r)%15,r,f) for a,r,f in Q))
  C=tuple((j-a)%15 for a in O)
 else:
  F=tuple(sorted(((a+j)%15,r,f) for a,r,f in Q))
  C=tuple((a+j)%15 for a in O)
 return F,cyc(C)
def key(Q,O):
 if not Q:return ((),())
 O=tuple(a for a in O if a in visible(Q))
 assert len(O)==len(visible(Q))
 return min([transform(Q,O,-a) for a,r,f in Q]+[transform(Q,O,a+r,True) for a,r,f in Q])
def orbit(Q,O):
 for j in range(15):
  yield transform(Q,O,j)
  yield transform(Q,O,j,True)
def lift_order(O):
 # The kernel expects all fifteen projected labels with the visible ones first.
 # Its detector discards every vertex not in the selected graph.
 return tuple(15+x for x in O+tuple(a for a in range(15) if a not in O))
def detect_placed(Q,O,G,mark):
 R=ring(G)
 I={(x,r):i for i,(x,r) in enumerate(zip(R,G)) if i!=mark}
 for F,V in sorted(set(orbit(Q,O))):
  if not all((a,r) in I for a,r,f in F):continue
  # Compare order on every visible spoke, not just a chosen path witness.
  W=cyc(tuple(a for a in R if a in visible(F)))
  if W!=V:continue
  yield tuple(sorted((I[a,r],f) for a,r,f in F))
