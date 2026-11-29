"""Independent factorial/ideal comparison for conditional event counts."""
from itertools import combinations,product,permutations
from math import factorial
from functools import lru_cache
from collections import Counter
from random import Random

# Relative order among representatives conditional on placements in one common gap.
# A representative is a singleton (0), the first (-1) or second (+1) of a chain.
def samegap(a,b):
    A=tuple(range(1 if a==0 else 2));B=tuple(range(2,3 if b==0 else 4))
    def val(S,i):return S[-1] if i==1 else S[0]
    ext=[L for L in permutations(A+B) if list(L.index(x) for x in A)==sorted(L.index(x) for x in A)
         and list(L.index(x) for x in B)==sorted(L.index(x) for x in B)]
    z=6*sum(L.index(val(A,a))<L.index(val(B,b)) for L in ext)
    assert z%len(ext)==0
    return z//len(ext)
assert [[samegap(a,b) for b in (-1,0,1)] for a in (-1,0,1)]==[[3,4,5],[2,3,4],[1,2,3]]

def placement(C):
    if len(C)==1:return [(x,) for x in range(*C[0])]
    return [(x,y) for x,y in product(range(*C[0]),range(*C[1])) if x<=y]

def gap(C):
    f=[0,1,2];j=3
    blocks=[]
    for T in C:blocks.append(tuple(range(j,j+len(T))));j+=len(T)
    n=j;size=2**sum(len(T)==2 for T in C)
    wins=[[0]*n for _ in range(n)];Z=0
    for F in product(*(placement(T) for T in C)):
        co=[0]*4;weight=1;g={};s={}
        for J,P in zip(blocks,F):
            tied=(len(J)==2 and P[0]==P[1])
            if len(J)==2 and not tied:weight*=2
            for i,(x,r) in enumerate(zip(J,P)):
                co[r]+=1;g[x]=r;s[x]=(2*i-1 if tied else 0)
        for c in co:weight*=factorial(c)
        Z+=weight
        for X,Y in combinations(blocks,2):
            for x,y in product(X,Y):
                p=(6 if g[x]<g[y] else 0) if g[x]!=g[y] else samegap(s[x],s[y])
                wins[x][y]+=weight*p
        for x in range(3,n):
            for y in range(3):
                if g[x]<=y:wins[x][y]+=6*weight
    assert all(z%(size*6)==0 for row in wins for z in row)
    assert Z%size==0
    return Z//size,[[v//(6*size) for v in row] for row in wins]

def exact(C):
    E={(0,1),(1,2)};blocks=[];n=3
    for T in C:
        J=[]
        for l,h in T:
            if l:E.add((l-1,n))
            if h<4:E.add((n,h-1))
            J.append(n);n+=1
        if len(J)==2:E.add(tuple(J))
        blocks.append(J)
    P=[sum(1<<i for i,j in E if j==a) for a in range(n)]
    N=(1<<n)-1
    @lru_cache(None)
    def tail(S):
        if S==N:return 1
        return sum(tail(S|1<<x) for x in range(n) if not S>>x&1 and not P[x]&~S)
    pre={0:1};W=[[0]*n for _ in range(n)]
    for S in range(1<<n):
        if not S in pre:continue
        for x in range(n):
            if S>>x&1 or P[x]&~S:continue
            U=S|1<<x;pre[U]=pre.get(U,0)+pre[S]
            for y in range(n):
                if not U>>y&1:W[x][y]+=pre[S]*tail(U)
    return tail(0),W,blocks
R=Random(993)
I=tuple(combinations(range(5),2));types=[(x,) for x in I]
types += [(x,y) for x,y in product(I,repeat=2) if x[0]<=y[0]<x[1]<=y[1]]
count=0
for _ in range(130):
 C=[R.choice(types) for i in range(R.randrange(0,6))]
 z,w=gap(C);t,b,blocks=exact(C)
 assert z==t
 for A,B in combinations(blocks,2):
    for x,y in product(A,B):
        assert w[x][y]==b[x][y]
        count+=1
 for A in blocks:
    for x,y in product(A,range(3)):
        assert w[x][y]==b[x][y]
        count+=1
print('130 independent ideal/Dirichlet systems;',count,'comparison counts match exactly')
