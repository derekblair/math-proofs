from itertools import combinations,permutations,product
from collections import Counter
from functools import lru_cache
def ball(z):return {z}|{z^(1<<i) for i in range(7)}
def edge(u,v):return (min(u,v),max(u,v))
def dg(e):return (e[0]^e[1]).bit_length()-1
@lru_cache(None)
def msets(W):
 if not W:return ((),)
 x,*rest=W
 return tuple((edge(x,y),)+J for y in rest if (x^y).bit_count()==1 for J in msets(tuple(z for z in rest if z!=y)))
@lru_cache(None)
def pm(W):
 if not W:return ((),)
 x,*rest=W
 return tuple((edge(x,y),)+J for y in rest for J in pm(tuple(z for z in rest if z!=y)))
def signs(C):
 m=0
 for e in C:m^=1<<dg(e)
 return m==127
def bounds(e):
 u,v=e;i=dg(e)
 return {(u&~(1<<i|1<<j),min(i,j),max(i,j)) for j in range(7) if j!=i}
@lru_cache(None)
def Dsz(C):
 d=set()
 for e in C:d^=bounds(e)
 return len(d)
for tt in [(0,1,6),(0,3,12),(0,1,2),(0,3,5)]:
 O=ball(tt[0])^ball(tt[1])^ball(tt[2]);assert len(O)==16
 kinds=[]
 for cond in [True,False]:
  gen=set()
  for z in range(128):
   if (z in O)!=cond:continue
   for js in combinations(sorted(y for y in O if (y^z).bit_count()==1),3 if cond else 2):
    W=tuple(sorted(O-{z}-set(js)))
    for M in msets(W):
     C=tuple(sorted(M+tuple(edge(z,j) for j in js)))
     assert len(C)==9
     if signs(C):gen.add(C)
  kinds.append(Counter(Dsz(c) for c in gen))
 print(tt,[sum(a.values()) for a in kinds],kinds)
def choices(u,v,L):
 axes=tuple(i for i in range(7) if (u^v)>>i&1)
 xx=[axes] if L==len(axes) else [axes+(k,k) for k in range(7) if k not in axes]
 seen=set()
 for z in xx:
  for pp in permutations(z):
   if pp in seen:continue
   seen.add(pp)
   t=u; W={u}; E=[]
   for k in pp:
    w=t^(1<<k)
    if w in W:break
    E.append(edge(t,w));W.add(w);t=w
   else:
    assert t==v
    yield tuple(E)
G=set()
for J in pm(tuple(sorted(ball(0)))):
 for long in range(len(J)):
  for U in product(*(list(choices(u,v,(u^v).bit_count()+2*(i==long))) for i,(u,v) in enumerate(J))):
   C=tuple(sorted(e for p in U for e in p))
   if len(C)==len(set(C))==9 and signs(C):G.add(C)
print('w8 raw',len(G),Counter(Dsz(c) for c in G))
remain={C for C in G if Dsz(C)<=32}; rep=[]
while remain:
 C=min(remain); orb=set()
 for p in permutations(range(7)):
  def f(w):return sum(1<<p[i] for i in range(7) if (w>>i)&1)
  orb.add(tuple(sorted(edge(f(u),f(v)) for u,v in C)))
 assert orb<=remain
 rep.append((C,Dsz(C),len(orb))); remain-=orb
print('c9 representatives',rep)
