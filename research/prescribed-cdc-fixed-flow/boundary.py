"""Small exact search for an obstruction to a prescribed Oum lift with phi fixed."""
from itertools import combinations, product
from typing import NamedTuple

def xor(rows):
    t=0
    for r in rows:t^=r
    return t

def dot(a,b):return (a&b).bit_count()%2

def audit(E,S,phi):
    V=sorted(set(sum(E,())))
    H=[i for i,e in enumerate(E)if i not in S]
    incl=[{i for i,e in enumerate(E)if v in e}for v in V]
    L=[v for v in V if len(incl[v]&S)==2]
    norm={v:next(n for n in range(1,8)if all(not dot(n,phi[i])for i in incl[v]))for v in L}
    c={v:next(iter(incl[v]-S))for v in L}
    for seq in product(*(tuple(n for n in range(8)if not dot(n,phi[i])) for i in H)):
        h=dict(zip(H,seq))
        if any(xor(h[e]for e in incl[v])for v in V if v not in L):continue
        if sum(h[c[v]]==norm[v]for v in L)%2:return h
    return None

def solve(E,S,phi):
    V=sorted(set(sum(E,())))
    incl=[{i for i,e in enumerate(E)if v in e}for v in V]
    L=[v for v in V if len(incl[v]&S)==2]
    d=[xor(phi[next(i for i in incl[v]if i!=e)]for v in edge)for e,edge in enumerate(E)]
    boundary={v:phi[next(iter(incl[v]-S))]for v in L}
    for raw in product(*( (boundary[v],) if v in L else tuple(range(8)) for v in V)):
        if all(raw[u]^raw[v]^d[i] in [0,phi[i]]for i,(u,v) in enumerate(E)):return raw
    return None

def flows(E):
    V=sorted(set(sum(E,())))
    D=[set(e for e,x in enumerate(E)if v in x)for v in V]
    for phi in product(range(1,8),repeat=len(E)):
        if all(not xor(phi[e]for e in I)for I in D):yield phi

if __name__=='__main__':
    E=list(combinations(range(4),2));S={i for i,(u,v)in enumerate(E)if v<3}
    from collections import Counter
    C=Counter()
    for phi in flows(E):
        h=audit(E,S,phi)
        x=solve(E,S,phi)
        assert (h is None)==(x is not None),(phi,h,x)
        C[bool(h)]+=1
        if h and C[True]==1:print('obstructing fixed flow',phi,h)
    print('K4 triangle:',E,sorted(S),C)
