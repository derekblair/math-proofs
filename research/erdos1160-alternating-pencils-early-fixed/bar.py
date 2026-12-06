"""Exact normalized-bar controls for a pair of fixed central steps over C2^2."""
from itertools import product
from collections import Counter

def ins(B,v):
    while v:
        p=v.bit_length()-1
        if p not in B:
            B[p]=v
            return True
        v^=B[p]
    return False

def pm(n,g,h):
    return 0 if g==0 or h==0 else 1<<((g-1)*(n-1)+h-1)

def d2(G,g,h,k):
    n=len(G)
    return pm(n,h,k)^pm(n,G[g][h],k)^pm(n,g,G[h][k])^pm(n,g,h)

def d1_cols(G):
    n=len(G)
    cols=[0]*n
    for g,h in product(range(1,n),repeat=2):
        v=pm(n,g,h)
        for r in (g,h,G[g][h]):
            cols[r]^=v
    return cols[1:]

def h2(G,reps=False):
    n=len(G)
    N=(n-1)**2
    D={}
    for g,h,k in product(range(1,n),repeat=3):
        ins(D,d2(G,g,h,k))
    C={}
    for v in d1_cols(G):
        ins(C,v)
    dim=N-len(D)-len(C)
    if not reps:
        return dim
    S=[]
    pivs=sorted(D)
    for f in range(N):
        if f in D: continue
        v=1<<f
        for i in pivs:
            if (D[i]&v).bit_count()%2: v^=1<<i
        if ins(C,v): S.append(v)
    assert len(S)==dim
    return S

def ext(G,c):
    n=len(G)
    return [[G[g%n][h%n]+n*((g//n)^(h//n)^((c&pm(n,g%n,h%n)).bit_count()%2))
             for h in range(2*n)] for g in range(2*n)]

def quad(bits):
    d=0
    for g,h in product(range(1,4),repeat=2):
        r=(bits&1)*(g&1)*(h&1)+((bits>>1)&1)*(g&1)*(h>>1)+(bits>>2)*(g>>1)*(h>>1)
        if r%2: d|=pm(4,g,h)
    return d

def pullback(q):
    return sum(pm(8,g,h) for g,h in product(range(1,8),repeat=2) if q&pm(4,g%4,h%4))

def cup_injective(G,c):
    T=list(product(range(1,len(G)),repeat=3))
    dc=[0]*((len(G)-1)**2)
    for i,t in enumerate(T):
        v=d2(G,*t)
        while v:
            k=(v&-v).bit_length()-1
            dc[k]|=1<<i
            v^=1<<k
    B={}
    for col in dc:
        ins(B,col)
    for j in range(2):
        cup=sum(1<<i for i,(g,h,k) in enumerate(T) if (g>>j)&1 and c&pm(8,h,k))
        assert ins(B,cup)

V=[[g^h for h in range(4)]for g in range(4)]
assert h2(V)==3
result=Counter()
for a in range(1,8):
    Q=ext(V,quad(a))
    assert h2(Q)<=3
    W=h2(Q,True)
    linear={}
    for b in d1_cols(Q)+[pullback(quad(k)) for k in (1,2,4)]:
        ins(linear,b)
    for j in range(1,1<<len(W)):
        c=0
        for i,v in enumerate(W):
            if j>>i&1: c^=v
        inflated=not ins(linear.copy(),c)
        assert inflated == (not (c&pm(8,4,4)))
        m=h2(ext(Q,c))
        result[inflated,m]+=1
        assert m<=(4 if inflated else 3)
        if not inflated: cup_injective(Q,c)
print("BAR-COHOMOLOGY-CONTROL", sorted(result.items()))
