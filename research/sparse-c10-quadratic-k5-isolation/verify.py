from math import factorial,prod
from collections import Counter,defaultdict
from itertools import combinations,product
from random import Random
from fractions import Fraction as F

a0=F(471320,10**6);a1=F(471321,10**6)
assert 25*a0*a0-33*a0+10>0>25*a1*a1-33*a1+10
assert F(2001555,10**6)<=1+17*a0/8<1+17*a1/8<F(2001558,10**6)
assert F(15,8)*(1+F(5,8)*(11-F(100498,10000)))<3
assert F(100498,10000)**2<101
print('exact primary-plan and low-neighborhood rate controls PASS')

rng=Random(312989)
p=list(combinations(range(4),2))
n=4
for shape in ('one','disjoint','adjacent'):
  for _ in range(600):
    if shape=='one':missing={(2,3)};group=(0,2);u,v=1,3
    if shape=='disjoint':missing={(0,3),(1,2)};group=(0,1);u,v=2,3
    if shape=='adjacent':missing={(1,3),(2,3)};group=(1,2);u,v=0,3
    W={e:[[rng.randrange(-3,4) if rng.randrange(3) else 0 for z in range(n)] for x in range(n)] for e in p}
    def w(i,j,a):return W[min(i,j),max(i,j)][a[min(i,j)]][a[max(i,j)]]
    direct=sum(prod(w(i,j,a) for i,j in p) for a in product(range(n),repeat=4))
    M1={}; M2={}; M3={}
    for R in product(range(n),repeat=2):
      if not W[group][R[0]][R[1]]:continue
      c=dict(zip(group,R))
      for z in range(n):
        cu={**c,u:z};cv={**c,v:z}
        M1[R,z]=W[group][R[0]][R[1]]*prod(w(g,u,cu) for g in group)
        M2[R,z]=prod(w(g,v,cv) for g in group)
    for x,y in product(range(n),repeat=2):M3[x,y]=w(u,v,{u:x,v:y})
    contraction=sum(z*M2[R,y]*M3[x,y] for (R,x),z in M1.items() for y in range(n))
    assert contraction==direct
print('1800 signed grouped-actual-edge closure controls PASS')

K5=set(combinations(range(5),2))
def part5(q):
    if len(q)==10:
        if max(q)==4:yield tuple(q)
        return
    for t in range(min(5,max(q)+2)):yield from part5(q+[t])
parts=[]
for Q in part5([0]):
    E=Counter(tuple(sorted((Q[i],Q[(i+1)%10]))) for i in range(10))
    if set(E)!=K5:continue
    assert set(E.values())=={1} and set(Counter(Q).values())=={2}
    parts.append(Q)
assert len(parts)==22
print('K5 ten-role coefficient -22 / normalized -132 PASS')

for B in range(1,30):
    N=5+10*B; G=[set() for i in range(N)]
    def edge(u,v): G[u].add(v);G[v].add(u)
    for i,j in K5:edge(i,j)
    for k,Q in enumerate(combinations(range(5),3)):
        S=range(5+k*B,5+(k+1)*B)
        for u,v in combinations(S,2):edge(u,v)
        for u,v in product(Q,S):edge(u,v)
    assert min(map(len,G))>=B+2 and max(map(len,G))<=6*B+4
    for Q in combinations(range(5),2):assert len(set.intersection(*(G[v] for v in Q)))>=3*B
    for Q in combinations(range(5),3):assert len(set.intersection(*(G[v] for v in Q)))>=B
    for Q in combinations(range(5),4):assert set.intersection(*(G[v] for v in Q))==set(range(5))-set(Q)
print('29 literal common-neighbor sampling countercontrols PASS')
