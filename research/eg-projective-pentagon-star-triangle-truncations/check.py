from itertools import combinations,product
from collections import Counter
canon={}
for u in (1,3,4,5):
 for v in (2,3,4,5):
  for w in (0,3,4,5):
   # labels 0(A),1(B),2(C) fixed; new labels in order appear
   olds=[x for x in dict.fromkeys([u,v,w]) if x>=3]
   if olds!=list(range(3,3+len(olds))):continue
   T=tuple(range(3+len(olds)))
   E=lambda x,y:tuple(sorted((x,y)))
   ext=[(0,u,2),(1,v,0),(2,w,1)]
   req={E(x,y) for p in ext for x,y in zip(p,p[1:])}
   rem=list(set(combinations(T,2))-req)
   possible=[]
   for mask in range(1<<len(rem)):
    es=req|{e for i,e in enumerate(rem) if mask>>i&1}
    if any((int(z in ext[a])+int(z in ext[b])+int(E(t,z) in es))==1 for t,(a,b) in enumerate(((0,1),(1,2),(2,0))) for z in T if t!=z):continue
    if any(len({E(x,z) in es for x in p})>1 for p in ext for z in T if z not in p):continue
    if any(sum(t in e for e in es)+sum(t in p for p in ext)>6 for t in T):continue
    possible.append(es)
   if possible:
    print((u,v,w),len(possible), possible[:2])
    canon[u,v,w]=possible
assert set(canon)=={(1,2,0),(1,3,3),(3,2,3),(3,3,0),(3,3,3)}
assert sum(map(len,canon.values()))==5
for (u,v,w),parts in canon.items():
 T=set((0,1,2,u,v,w))
 ext=[(0,u,2),(1,v,0),(2,w,1)]
 for E in parts:
  assert E==set(combinations(sorted(T),2))
  assert 3+9+len(E)==3*(3+len(T))-3
  deg=sorted(sum(x in n for n in ext)+sum(x in e for e in E) for x in T)
  assert deg==([5]*3 if len(T)==3 else [5,5,5,6])
hit=lambda d,m:d+m<=16<=d+2*m
assert all(hit(7+5+W+5-10,2+i) for W,i in ((5,0),(5,1),(6,0)))
assert hit(14,1) and hit(15,1)
print('PASS B2 separator three variants; 5 exterior alias/edge patterns and exact degrees')
