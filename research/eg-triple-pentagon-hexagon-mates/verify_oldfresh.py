from itertools import product
from collections import Counter
from functools import lru_cache
A=(0,1,2,3,4,5); B=(1,0,6,7,8,9)
def edges(f): return frozenset(tuple(sorted(e)) for e in zip(f,f[1:]+f[:1]))
def ov(f,g):
 s=set(f)&set(g); return not s or (len(s)==2 and tuple(sorted(s)) in edges(f)&edges(g))
@lru_cache(None)
def bad(E):
 ne=[set() for i in range(1+max(max(e) for e in E))]
 for u,v in E:ne[u].add(v);ne[v].add(u)
 if max(map(len,ne))>3:return True
 def dfs(s,x,d,used):
  for y in ne[x]:
   if y<s:continue
   if y==s:
    if d in (3,4,8,16):return True
   elif not used>>y&1 and d<16 and dfs(s,y,d+1,used|1<<y):return True
  return False
 return any(dfs(s,s,1,1<<s) for s in range(len(ne)))

def ren(n,k):
 def f(w,h):
  if len(w)==k:yield w;return
  for x in range(h+1):
   if x not in w:yield from f(w+(x,),h+(x==h))
 return f((),n)
stats=Counter()
for w in ren(10,4):
 C=(2,3,*w)
 if len(set(C))<6 or not ov(A,C) or not ov(B,C):continue
 if bad(edges(A)|edges(B)|edges(C)):continue
 stats['C']+=1
 for w in ren(max(C+B+A)+1,2):
  P=(5,0,6,*w)
  if len(set(P))<5 or not all(ov(P,f) for f in (A,B,C)):continue
  if bad(edges(A)|edges(B)|edges(C)|edges(P)):continue
  stats['P']+=1
  for w in ren(max(C+B+A+P)+1,2):
   Q=(4,3,C[2],*w)
   if len(set(Q))<5 or set(Q)&set(P) or not all(ov(Q,f) for f in (A,B,C)):continue
   if bad(edges(A)|edges(B)|edges(C)|edges(P)|edges(Q)):continue
   stats['Q']+=1
   print('MISS', C,P,Q)
print(stats)
assert stats==Counter(C=9,P=2)
