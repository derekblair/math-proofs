"""Toy mixed-disclosure controls and exact finite witness checks."""
from collections import Counter
from itertools import combinations, product

bits=list(product((0,1),repeat=6))
def transcript(k,pol):
    out=Counter()
    for t,u,h,g,r,s in bits:
        a,b=k^t^h,k^u^g
        # Pick either allowed individual Hall share of alias A, adapt to it.
        sa=r^(h if (a^b^(pol&1)) else 0)
        ea=(sa^a^((pol>>1)&1))
        va=t if ea else h
        # The B partial and full disclosure choice depend on the A disclosure.
        sb=s^(g if (va^b^((pol>>2)&1)) else 0)
        eb=sb^va^((pol>>3)&1)
        vb=u if eb else g
        out[(a,b,sa,ea,va,sb,eb,vb)]+=1
    return out
for pol in range(16):
    assert transcript(0,pol)==transcript(1,pol)
# Toy alias reuse gives a complete DEK, although each alias explicitly
# discloses at most one named factor.
for k,t,u,h,g in product((0,1),repeat=5):
    x_hreuse=k^t^h
    assert x_hreuse^t^h==k  # T from alias A, shared H disclosed by B
    x_treuse=k^t^g
    assert x_treuse^g^t==k  # H from alias A, shared T disclosed by B
Q=list(map(set,combinations(range(7),5)))
faults=list(map(set,combinations(range(7),2)))
assert all(len(a&b)>=3 for a in Q for b in Q)
assert all(any(not(a&f) for a in Q) for f in faults)
assert all((a&b)-f for a in Q for b in Q for f in faults)
rows=[{(row,col) for row in group for col in range(8)}
      for group in (range(3),range(3,6),range(6,8))]
assert len(set.union(*rows))==64
print(f'ENVELOPE-CONTROLS-PASS adaptive_policies=16 toy_worlds_per_key={len(bits)} quorum_fault_pairs={len(Q)**2*len(faults)} cover_cells=64')
