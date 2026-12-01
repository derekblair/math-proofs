from itertools import product
def hit(d,m):return any(d+m<=t<=d+2*m for t in (8,16,32))
assert hit(9+7+6-6,0) and hit(9+7+5-6,1)
assert hit(9+5+6-4,0) and hit(9+5+5-4,1)
counts={}
for b in range(1,5):
 large={0,b}
 survivors=[]
 for mask in product((0,1),repeat=9):
  P={i for i,m in enumerate(mask) if m}
  S=set(range(9))-large
  if not P<=S or any((x+1)%9 in P for x in P):continue
  if any(o%9 in S and o%9 not in P for o in (-1,1)):continue
  if any(1+7-len(P)+sum((p+o)%9==0 for o in (-1,1))>5 for p in P):continue
  assert len(P)==4
  survivors.append(tuple(sorted(P)))
 counts[b]=survivors
print('Low N0 with two larger seats including heptagon: exact seat relaxation',counts)
