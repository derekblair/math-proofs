from itertools import product
from collections import defaultdict,Counter
from pathlib import Path
import json

def q(x):
 return ((x&3)==3)^((x&12)==12)^((x&48)==48)^bool(x&1)^bool(x&2)
def pol(x,y):return q(x)^q(y)^q(x^y)
def ch(v):return 1-2*v
def fw(x,J):return sum(u*ch((i&J).bit_count()%2) for i,u in enumerate(x))
U=defaultdict(set);V=defaultdict(set)
for Q in (False,True):
 for L in product((-12,-4,4,12) if Q else (-8,0,8),repeat=4):
  H=tuple(fw(L,j) for j in range(4))
  if any(x%8 for x in H):continue
  c=L.count(0)+2*(L.count(4)+L.count(-4));h=L.count(0)
  U[Q,abs(H[0])//4].add((c,h,*tuple(x*x//64 for x in H[1:])))
for L in product((-14,-6,2,10),repeat=4):
 H=tuple(fw(L,j)//4 for j in range(4))
 V[H[0]].add((L.count(-6)+L.count(2),*tuple(x*x//4 for x in H[1:])))
Span={}
for y in range(2,64):
 for z in range(2,64):
  if z in (y,1^y):continue
  Span.setdefault((pol(1,y),pol(1,z),pol(y,z)),(0,1,y,z))
assert len(Span)==8
Cases=set(); Real=set()
for w,S in [(0,(0,1,4,5)),(0,(0,1,2,3)),*((0,S) for S in Span.values()),(2,(0,1))]:
 Y=[-8+ch(q(a))*sum(-ch(q(x)^pol(a,x))*(2 if w else 1) for x in S) for a in range(64)]
 if min(Y)<-14 or sum((y+8)%3!=0 for y in Y)>44:continue
 for sig in ((0,) if w else range(1<<len(S)-1)):
  j=[0 if w else abs(sum(ch(pol(a,x)^bool(i and (sig>>(i-1)&1))) for i,x in enumerate(S))) for a in range(64)]
  for c in range(64):
   types=Counter((int(q(a^c)),Y[a],j[a]) for a in range(64))
   if all(U.get((Q,u)) and V.get(y) for Q,y,u in types):
    typ=tuple(sorted((*Q,n) for Q,n in types.items()))
    Cases.add((w,typ)); Real.add((w,tuple(Y),typ))
print('profiles',Counter(w for w,T in Cases))
data=[]
for w,C in sorted(Cases):
 possible={}
 for m in range(16,45,4):
  target=92-2*m
  D={(0,0):1}
  for Q,y,j,n in C:
   X={(c,h,k) for c,h,*_ in U[Q,j] for k,*_ in V[y]}
   for _ in range(n):
    L=defaultdict(int)
    for (c,h),M in D.items():
     for a,b,k in X:
      if c+a<=target:L[c+a,min(2,h+b)]|=(M<<k)&((2<<m)-1)
    D=L
  if D.get((target,2),0)>>m&1:
   data.append((w,m,C))
print('reachable',Counter((w,m) for w,m,C in data))
expected={(0,16):7,(0,20):7,(0,24):7,(0,28):7,(0,32):7,(0,36):4,
          (2,32):3,(2,36):3,(2,40):3,(2,44):3}
assert Counter((w,m) for w,m,C in data)==expected
for w,m,C in data:
    outside=sum(n for Q,y,j,n in C if y==-8)
    assert outside==(32 if w==2 else 48)
print('Exact scalar screen: four deletions or two flips only')


O={(w,C) for w,m,C in data}
roots={}
for w in (0,2):
    P={Y for f,Y,C in Real if f==w and (w,C) in O}
    assert len(P)==1
    roots[w]=next(iter(P))
root=roots[2]
