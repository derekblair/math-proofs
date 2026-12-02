from itertools import permutations,combinations
from random import Random
from functools import cache
R=Random(229166)
for n in range(4,8):
 perms=list(permutations(range(n))); index={p:i for i,p in enumerate(perms)}
 pairs=list(combinations(range(n),2)); adj=[i for i,(a,b) in enumerate(pairs) if b==a+1]
 @cache
 def down(p):
  out=1<<index[p]
  for i in range(n-1):
   if p[i]>p[i+1]:
    q=p[:i]+(p[i+1],p[i])+p[i+2:]
    out|=down(q)
  return out
 dirs=[sum(1<<i for i,p in enumerate(perms) if p.index(a)>p.index(b)) for a,b in pairs]
 downsets=[down(p) for p in perms]
 def ev(W):
  total=W.bit_count(); arr=[(W&X).bit_count() for X in dirs]
  if max(arr)*2>=total:return None
  return total,arr,max(arr[i] for i in adj)
 for z in range(300000):
  choices=tuple(R.randrange(len(perms)) for _ in range(R.randrange(2,10)))
  W=0
  for i in choices:W|=downsets[i]
  e=ev(W)
  if e and 3*e[2]<e[0]<=3*max(e[1]):
   print('COUNTEREXAMPLE',n,choices,[perms[i] for i in choices],e,flush=True);quit()
 print('done',n,flush=True)
