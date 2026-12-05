#!/usr/bin/env python3
"""Independent exact tuple-set replay for the small projection facts."""
from itertools import product
L=(0,2,1,3); R=(0,3,1,2)
def fold(X,Y):
 return frozenset(tuple(C[x]^D[y] for x,y in zip(u,v)) for u,v in product(X,Y) for C,D in ((L,R),(R,L)))
def support(F):return [i for i in range(len(next(iter(F)))) if any(w[i] for w in F)]
def dirty(F):return [i for i in support(F) if any(not w[i] for w in F)]
def trans(F,t):return frozenset(tuple(a^b for a,b in zip(w,t)) for w in F)
def pure(F):
 from itertools import combinations
 return any(all(trans(F,[a if h in (i,j) else 0 for h in range(3)])==F for a in (1,2)) for i,j in combinations(range(3),2))
S=[frozenset({tuple(int(j==i) for j in range(3))}) for i in range(3)]
A=set(S)
for i,X in enumerate(S):
 for Y in S[:i+1]:
  F=fold(X,Y)
  if F not in A:
   A.add(F);S.append(F)
assert len(S)==83
assert min(len(F) for F in S if len(support(F))==3 and len(dirty(F))>=2)==8
assert min(len(F) for F in S if len(dirty(F))==3)==12
Q=[F for F in S if len(F)==8 and len(support(F))==3 and not pure(F)]
assert len(Q)==3
for F in Q:
 C=[F]+[frozenset(tuple(c[a] for a in x) for x in F) for c in (L,R)]
 for i in range(3):
  for j in range(i):
   assert all(trans(C[i],u)!=C[j] for u in product(range(4),repeat=3))
print('83 exact projected-three states: minima 8 for two dirty and 12 for three dirty; 3 labelled physical Q8 states, all three stem gauges inequivalent modulo every translation')

def check_four(path):
 least=65; count=0
 for row in open(path):
  f=int(row.split()[0],16)
  F=[]
  for x in range(64):
   if (f>>x)&1:
    p,v=divmod(x,8)
    p|=(p.bit_count()%2)<<3;v|=(1-v.bit_count()%2)<<3
    F.append(tuple(2*(p>>j&1)+(v>>j&1) for j in range(4)))
  if len(dirty(F))==4:
   least=min(least,len(F));count+=1
 assert least==36
 print('proper-four Kfree all-dirty minimum36,',count,'orbits all widths')
if __name__=='__main__':
 import sys
 check_four(sys.argv[1])
