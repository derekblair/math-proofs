from collections import Counter
from itertools import combinations, permutations, product
from math import factorial,prod
from random import Random

def partition(a):
    if len(a)==6:
        yield a
    else:
        for i in range(max(a)+2):yield from partition(a+[i])

def shape(a):
    e=Counter(tuple(sorted((a[i],a[(i+1)%6]))) for i in range(6))
    if any(x==y for x,y in e):return None
    t=max(a)+1
    return t,min(tuple(sorted((min(p[x],p[y]),max(p[x],p[y]),M)
           for (x,y),M in e.items())) for p in permutations(range(t)))

literal=[
(2,((0,1,6),),4),
(3,((0,1,2),(0,2,2),(1,2,2)),-4),
(3,((0,1,2),(0,2,4)),-12),
(4,((0,1,1),(0,2,1),(0,3,2),(1,3,1),(2,3,1)),9),
(4,((0,1,1),(0,2,1),(1,3,1),(2,3,3)),6),
(4,((0,1,2),(0,2,2),(0,3,2)),4),
(4,((0,1,2),(0,2,2),(1,3,2)),3),
(5,((0,1,1),(0,2,1),(0,3,1),(0,4,1),(1,2,1),(3,4,1)),-3),
(5,((0,1,1),(0,2,1),(0,3,2),(1,4,1),(2,4,1)),-6),
(6,((0,1,1),(0,2,1),(1,3,1),(2,4,1),(3,5,1),(4,5,1)),1)]
coeff=Counter();counts=Counter()
for a in partition([0]):
    shape0=shape(a)
    coeff[shape0]+=prod((-1)**(s-1)*factorial(s-1) for s in Counter(a).values())
    counts[shape0]+=1
assert sum(counts.values())==203 and counts[None]==162
assert {s:c for s,c in coeff.items() if s}=={(t,e):c for t,e,c in literal}
print('203 partition witnesses, 41 loop-free, nine proper quotient shapes PASS')

def sq(A):
    n=len(A)
    return [[sum(A[u][x]*A[x][v] for x in range(n)) for v in range(n)] for u in range(n)]

def test(w):
    V=range(len(w)); W2=[[u*u for u in rr] for rr in w]; D=[sum(r) for r in W2]; S=sq(w); S2=sq(W2)
    t=[sum(w[u][v]*S[u][v] for v in V) for u in V]
    closure3=sum(sum(S[u][x]*w[x][v] for x in V)**2 for u in V for v in V)
    heavy=sum(W2[u][v]*S[u][v]**2 for u in V for v in V)
    cubed=sum(w[u][v]**3*sum(w[u][x]*S[x][v] for x in V) for u in V for v in V)
    leaf=sum(D[u]*S[u][v]**2 for u in V for v in V)
    q=[sum(w[u][v]**6 for u in V for v in V),
       sum(W2[u][v]*S2[u][v] for u in V for v in V),
       sum(D[u]*sum(w[u][v]**4 for v in V) for u in V),
       heavy,cubed,sum(x**3 for x in D),
       sum(D[u]*W2[u][v]*D[v] for u in V for v in V),
       sum(x*x for x in t),leaf,closure3]
    direct=0
    for us in combinations(V,6):
        for a in permutations(us[1:]):
            if a[0]>a[-1]:continue
            x=(us[0],)+a
            direct+=prod(w[x[i]][x[(i+1)%6]] for i in range(6))
    assert sum(x[-1]*y for x,y in zip(literal,q))==12*direct

r=Random(654781); count=0
for n in (2,3,4,5,6,7,8):
    keys=list(combinations(range(n),2))
    for mask in (range(1<<len(keys)) if n<=5 else range(300)):
        W=[[0]*n for _ in range(n)]
        for i,(u,v) in enumerate(keys):
            if (mask>>i)&1 if n<=5 else r.randrange(4):
                W[u][v]=W[v][u]=r.randrange(-4,5)
        test(W);count+=1
print(count,'signed sparse/dense trace-correction versus literal cycle counts PASS')
