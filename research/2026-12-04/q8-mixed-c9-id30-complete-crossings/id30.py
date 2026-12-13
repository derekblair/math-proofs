from collections import Counter
from itertools import permutations
from math import factorial
from parity57 import mark,placements,expand,pm,bits
from bases import D,readP
import pilot
L,H=readP()[30]; assert H==(23,) and L==(0,3,12)
t,Bs=mark(30); assert len(Bs)==8 and sum(t)==5
def f(v,p):return sum((v>>i&1)<<j for i,j in enumerate(p))
A=[]
for p in permutations(range(7)):
 if any(t[j]!=t[p[j]] for j in range(7)):continue
 for d in L:
  if d.bit_count()%2==0 and {f(v,p)^d for v in L}==set(L) and {f(v,p)^d for v in H}==set(H):A.append((p,d))
maps=[tuple(f(v,p)^d for v in range(128)) for p,d in A]
def bv(m,B):return sum(1<<m[v] for v in bits(B))
def ev(m,C):return tuple(sorted(tuple(sorted((m[u],m[v]))) for u,v in C))
I=set(Bs); groups=[]
while I:
 b=min(I); orb={bv(m,b) for m in maps};assert orb<=I;I-=orb
 stem=Counter()
 for d,*_,k,z in placements(b,sum(t)):
  if d!=(3,2,2):stem[d]+=z*factorial(k)
 groups.append((sum(stem.values()),b,len(orb),tuple(sorted(stem.items()))))
for raw,b,w,S in sorted(groups):print(Bs.index(b),w,raw,S)
assert sum(w*raw for raw,b,w,S in groups)==12336
assert len(A)==4 and sum(raw for raw,*_ in groups)==8040
print('summary',len(A),len(groups),sum(raw for raw,*_ in groups),sum(w*raw for raw,b,w,S in groups))
