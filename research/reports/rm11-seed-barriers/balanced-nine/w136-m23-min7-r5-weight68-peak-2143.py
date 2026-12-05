from collections import Counter
def H(v):
 return [sum(t*(-1)**((y&x).bit_count()%2) for x,t in enumerate(v))for y in range(len(v))]
B=(0,1,2,4,8,16);C=Counter();D=Counter()
for x in set(range(32))-set(B):
 for z in (-1,1):
  a=[(-t+1)%3-1 for t in H([int(u in B)+z*int(u==x)for u in range(32)])]
  u=4*sum(bool(t)for t in a)
  if u not in (68,92):continue
  D[u,max(abs(4*y) for y in H(a))]+=1
  if u!=68:continue
  C[tuple(sorted(Counter(4*y for y in H(a)).items()))]+=1
assert C=={((-20,6),(-12,15),(12,10),(52,1)):6}
P={6,-2,-10,-18}
assert [t for t in range(-14,15,2)if t%4==2 and (52-3*t in P or 3*t-52 in P)]==[14]
assert D=={(68,52):6,(92,60):20};print('All 26 exceptional rank-five charts have peak 52 or 60, exceeding 36.')
