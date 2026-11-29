"""Exact fractional return certificates for the four-label threshold."""
from itertools import permutations, combinations
from collections import Counter
from functools import lru_cache

K=4
P=list(permutations(range(K)))
I={p:i for i,p in enumerate(P)}
E=[]
for m in range(2,K+1):
 for S in combinations(range(K),m):
  for s in permutations(S[1:]):
   c=(S[0],*s)
   p=list(range(K))
   for a,b in zip(c,c[1:]+c[:1]):p[a]=b
   to=[I[tuple(p[i] for i in q)] for q in P]
   E.append((c,tuple(1<<i for i in to),1<<to.index(0)))
cycle_to={c:i for i,(c,_,_) in enumerate(E)}

def normal(c):
 j=c.index(min(c));return c[j:]+c[:j]

rels=[[cycle_to[normal(tuple(p[i] for i in c))] for c,_,_ in E] for p in P]
invs=[cycle_to[normal(tuple(reversed(c)))] for c,_,_ in E]

def advance(M,e):
 inv=E[e][2]
 if M&inv:return 0
 Q=M;to=E[e][1]
 while M:
  q=(M&-M).bit_length()-1;M&=M-1
  Q|=to[q]
 return Q

def orbit(W):
 R=tuple(invs[i] for i in reversed(W))
 return set(tuple(p[i] for i in a) for a in (W,R) for p in rels)

def gen(d,reverse=True):
 todo=[(1,())]
 while todo:
  M,S=todo.pop()
  if len(S)==d:
   if not reverse or S==min(orbit(S)):yield S
   continue
  for i,(c,_,_) in enumerate(E):
   if not S and c!=tuple(range(len(c))):continue
   Q=advance(M,i)
   if not Q:continue
   V=(*S,i)
   if any(tuple(p[j] for j in V)<V for p in rels):continue
   todo.append((Q,V))

def returning(S):
 offsets=[];sz=0;trans=[]
 for e in S:
  c=E[e][0];O={}
  for a,b in zip(c,c[1:]+c[:1]):
   O[a]=(b,sz);sz+=1
  offsets.append(sz);trans.append(O)
 rows=set()
 for i in range(K):
  z=[(i,0)]
  for T in trans:z=z+[(T[u][0],b|(1<<T[u][1])) for u,b in z if u in T]
  rows.update(b for u,b in z if u==i and b)
 return sz,offsets,sorted(rows)

def unit_cert(W):
 sz,offs,rows=returning(W)
 layers=[sum(1<<i for i in range(a,b)) for a,b in zip([0]+offs,offs)]
 tab=[[] for i in range(sz)]
 for u in rows:
  for i in range(sz):
   if u>>i&1:tab[i].append(u)
 @lru_cache(None)
 def cover(F):
  if F==0:return ()
  A=min((tab[i] for i in range(sz) if F>>i&1),key=len)
  for u in A:
   if u&F==u:
    ex=cover(F^u)
    if ex is not None:return (u,)+ex
  return None
 def test():
  for t in range(1,len(W)+1):
   for M in combinations(layers,t):
    ex=cover(sum(M))
    if ex is not None:return ex
 ex=test();cover.cache_clear();return ex


def verify(W,cert):
 sz,offs,returns=returning(W)
 used=0
 for u in cert:
  assert u in returns and not used&u
  used|=u
 assert used
 for a,b in zip([0]+offs,offs):
  block=(used>>a)&((1<<(b-a))-1)
  assert block in (0,(1<<(b-a))-1)

def audit():
 c=Counter()
 for W in gen(7):
  z=unit_cert(W)
  assert z is not None, W
  verify(W,z)
  c[len(z)]+=1
 assert sum(c.values())==49229
 print('49,229 canonical product-free words; all have unit certificates:',dict(sorted(c.items())))
 W=tuple(cycle_to[c] for c in ((0,1),(0,2,3),(1,2),(0,1,3),(2,3),(0,2,1),(1,3),(0,2,3)))
 M=1
 for i in W:
  M=advance(M,i)
  assert M, W
 W2=tuple(cycle_to[c] for c in ((0,1),(0,2,3),(1,2),(0,1,3),(0,2,1),(1,3)))
 verify(W2,[70,1544,2080,4097,8336,16640])
 print('checked an eight-layer product-free word and its six-layer unit certificate')
 from serial_replay import replay
 assert replay(4)==6
 print('six-layer lower bound checked by exact distances')

if __name__=='__main__':
 audit()
