"""Independent 1-mark replay with exact terminal-cut formula, no max flow."""
from itertools import combinations,product,permutations
from collections import Counter
peers=list(combinations(range(5),2))
ports=(0,0,1,2,2)   # branches indexed left-mid-right.
Q=list(permutations((1,2,3)))
fittings=[]
for i,j in peers:
 x=[1]*5;x[i]=2;x[j]=3
 D=set()
 for a,b,c in product(Q,repeat=3):
  y=(a[0],a[1],b[0],c[0],c[1],a[2],b[2])
  z=(*x,b[1],c[2])
  D.add(sum((u!=v)<<h for h,(u,v)in enumerate(zip(y,z))))
 fittings.append(D)
def mask(X):return sum(1<<peers.index(tuple(sorted(e)))for e in X)
P=set();B=set()
for p in permutations(range(5)):
 P.add(mask(zip(p,p[1:]+p[:1])))
 B.add(mask([(p[i],p[j])for i,j in ((0,1),(0,2),(1,2),(0,3),(0,4),(3,4))]))
Q4={mask([(p[i],p[j])for i,j in ((0,1),(1,2),(2,3),(3,0))])for p in permutations(range(5))}
counts=Counter()
goodC4=0
for m in product((0,1,2),repeat=7):
 # Each macro-edge cost is min(s,2) if both ends on hub side,
 # one if on opposite sides, zero if both on mark side.
 def cost(j,a,b):return (m[j] if not a and not b else int(a!=b))
 d=min(sum(cost(j,0,t[i])for j,i in enumerate(ports))+cost(5,t[0],t[1])+cost(6,t[1],t[2])for t in product((0,1),repeat=3))
 same=sum((j==0)<<i for i,j in enumerate(m))
 unequal=sum((j==1)<<i for i,j in enumerate(m))
 r=sum(any(not b&same and b&unequal==unequal for b in D)<<i for i,D in enumerate(fittings))
 if d>=4:
  assert any(r&g==g for g in Q4)
  goodC4+=1
 counts[d,r.bit_count(),any(r&~p==0 for p in P),any(r&~b==0 for b in B)]+=1
assert sum(n for (d,s,p,b),n in counts.items() if d>=4)==2044
assert not any(d>=4 and (p or b)for d,s,p,b in counts)
print("robust modes with a C4 in their relation:",goodC4)
for d in range(6):
 print(d,'modes',sum(n for (e,*_),n in counts.items()if d==e),'C5',sum(n for (e,s,p,b),n in counts.items()if e==d and p),'bowtie',sum(n for (e,s,p,b),n in counts.items()if e==d and b))
