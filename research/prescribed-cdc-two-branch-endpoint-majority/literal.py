#!/usr/bin/env python3
"""Independent full six-label tuple oracle for scalar slices and a literal extremizer."""
from functools import cache
from itertools import product
from ast import literal_eval
from random import Random
import sys
L=(0,2,1,3);R=(0,3,1,2)
def fork(P,Q):
 return frozenset(tuple(a[x]^b[y] for x,y in zip(p,q)) for p,q in product(P,Q) for a,b in ((L,R),(R,L)))
@cache
def F(T,n):
 if isinstance(T,int):return frozenset([tuple(int(j==T) for j in range(n))])
 return fork(*(F(t,n) for t in T))
def p_sum(P,Q):return frozenset(tuple(x^y for x,y in zip(p,q)) for p,q in product(P,Q))
T=[]
for a,b in zip(open(sys.argv[1]),open(sys.argv[2])):
 f,n,*_=a.split()
 if f=="31" and int(n)<=48:T.append(literal_eval(b))
r=Random(642862)
for j in range(32):
 X,Y=r.choice(T),r.choice(T)
 G=F(((X,5),(Y,5)),6)
 P,Q=F(X,5),F(Y,5)
 sizes=[sum(row[5]==c for row in G) for c in range(4)]
 assert sizes==[len(fork(P,Q)),len(p_sum(P,Q)),len(fork(P,Q)),len(fork(P,Q))]
X=(((((4,0),2),1),3),5)
Y=(((((2,0),4),1),5),3)
assert len(F((X,Y),6))==584
print('32 direct literal same-isolate four-fibre checks and distinct-isolate width584 fixture')
