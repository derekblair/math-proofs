from itertools import combinations,permutations
from collections import Counter
import json
V=tuple(range(5));edges=set(combinations(V,2))
def norm(C):
 return min(tuple(S[i:]+S[:i]) for S in (C,C[::-1]) for i in range(len(S)))
def pairs(C):
 return [tuple(sorted(x)) for x in zip(C,C[1:]+C[:1])]
L={k:sorted({norm(c) for c in permutations(V,k)}) for k in (3,4,5)}
pre=[(0,1,2),(0,3,4)]
allP=[]
for rough in (tuple(L[4]),tuple(L[5])):
 num=2 if len(rough[0])==4 else 1
 for a in combinations(rough,num):
  for b in combinations(set(L[3])-set(pre),4-num):
   faces=tuple(sorted(pre+list(a)+list(b)))
   assert len(faces)==6
   C=Counter(x for f in faces for x in pairs(f))
   if any(C[e]!=2 for e in edges):continue
   for v in V:
    link=Counter()
    for f in faces:
     if v not in f:continue
     i=f.index(v);p=f[i-1];q=f[(i+1)%len(f)]
     link[tuple(sorted((p,q)))]+=1
    if len(link)!=4 or set(link.values())!={1} or Counter(z for p in link for z in p)!={i:2 for i in V if i!=v}:break
    if v==0 and set(link)!=set(pairs((1,2,3,4))):break
   else:allP.append(faces)
print(len(allP),Counter(tuple(sorted(map(len,x))) for x in allP))
A=json.load(open('k5-faces.json'));assert set(allP)=={tuple(tuple(t)for t in row) for row in A}
