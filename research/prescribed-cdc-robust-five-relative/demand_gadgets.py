"""Find local rooted gadgets whose entire load profile lies in a demand orbit."""
from itertools import permutations
from functools import lru_cache
PER=tuple(permutations(range(5)))
PAL=tuple((0,)+p for p in permutations((1,2,3)))
P2=(0,2,1,3);P3=(0,3,2,1);SW=(0,1,3,2)
def morph(x,relabel):
 return sum(relabel[(x>>(2*i))&3]<<(2*i) for i in range(5))
def markmap(x,perm):
 return sum(((x>>(2*i))&3)<<(2*perm[i]) for i in range(5))
@lru_cache(None)
def orbs(A):
 return {tuple(sorted(markmap(x,p) for x in A)):p for p in PER}
def prod(A,B):
 C={morph(x,P2)^morph(y,P3) for x in A for y in B}
 return tuple(sorted(C|{morph(x,SW) for x in C}))
def relabel(T,p):
 if isinstance(T,int):return p[T]
 return tuple(relabel(t,p) for t in T)
def dtype(x):
 freq=tuple(sorted((sum((x>>(2*i))&3==c for i in range(5)) for c in (1,2,3)),reverse=True))
 return freq
W=[(1,)];marks={(1,):0};forms={}
for A in W:
 for B in W[:W.index(A)+1]:
  for V,p in orbs(B).items():
   C=prod(A,V)
   if len(C)>6:continue
   orbit=orbs(C);D=min(orbit)
   if D not in marks:
    W.append(D);marks[D]=relabel((marks[A],relabel(marks[B],p)),orbit[D])
 for i in range(5):
  delta={x^(1<<(2*i)) for x in A}
  ts={min(morph(y,p) for p in PAL) for y in delta}
  if len(ts)==1:
   t=next(iter(ts))
   if t not in forms:
    forms[t]=(marks[A],i,A,dtype(t))
print("small closure",len(W),[(len(A),marks[A]) for A in W])
print("fixed-label orbits gained:",forms)
