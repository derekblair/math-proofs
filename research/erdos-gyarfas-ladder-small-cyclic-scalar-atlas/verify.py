#!/usr/bin/env python3
"""Check cyclic affine marker certificates without running either search."""
from functools import lru_cache
from itertools import combinations, product
import json
from math import gcd
from pathlib import Path
import sympy as s

x=s.Symbol("x")
DATA=json.loads(Path(__file__).with_name("charts.json").read_text())
BASE={
 "theta": ((0,2,3,1,0),(0,4,5,1,0),(3,1),(5,1)),
 "b1": ((0,1,2,3,0),(0,4,5,6,7,4,0),(3,0),(7,4)),
 "b2": ((0,1,2,3,0),(0,8,4,5,6,7,4,8,0),(3,0),(7,4))}
EDGES={k:{tuple(sorted(e)) for w in v[:2] for e in zip(w,w[1:])} for k,v in BASE.items()}
@lru_cache(None)
def cyclo(m): return s.Poly(s.cyclotomic_poly(m,x),x)
@lru_cache(None)
def zeros(m,F):
    P=s.Poly.from_list(F[::-1],x)
    C=cyclo(m)
    r=int(C.resultant(P))
    assert r, "a characteristic-zero collision"
    out=set()
    for p in s.factorint(abs(r)):
        if p==2 or m%p==0:continue
        h=s.gcd(C.set_modulus(p),P.set_modulus(p))
        for f,_ in h.factor_list()[1]:
            out.add((int(p),tuple(int(c) for c in f.monic().all_coeffs())))
    return frozenset(out)

def trace(kind,row,m,u,t,root=None,prime=None):
    X,Y,g,h=BASE[kind]
    W=(X,Y,X[::-1],Y[::-1])
    U,V=row["x"],row["y"]
    for A in (U,V):
        assert A and set(A) <= {0,1,2,3}
        assert A.count(0)==A.count(2) and A.count(1)==A.count(3)
    inv=lambda A:[a^2 for a in A[::-1]]
    walk=[0]
    for letter in U+V+inv(U)+inv(V):
        for z in W[letter][1:]:
            if len(walk)>1 and walk[-2]==z:walk.pop()
            else:walk.append(z)
    while len(walk)>3 and walk[1]==walk[-2]:walk=walk[1:-1]
    n=len(walk)-1
    assert walk[0]==walk[-1] and n>=4 and n&(n-1)==0
    S, phase, coeff=[],0,[0]*m
    for a,b in zip(walk,walk[1:]):
        S.append((a,phase,tuple(coeff)))
        e=(a,b)
        assert tuple(sorted(e)) in EDGES[kind]
        if e==g: phase=(phase+u)%m
        if e==g[::-1]: phase=(phase-u)%m
        if e==h:
            coeff[phase]+=1
            phase=(phase+t)%m
        if e==h[::-1]:
            phase=(phase-t)%m
            coeff[phase]-=1
    assert not any(coeff) and phase==0
    assert len(S)==len(set(S))
    if root is not None:
        marked={(a,b,sum(c*pow(root,i,prime) for i,c in enumerate(F))%prime) for a,b,F in S}
        return len(marked)==n
    out=set()
    for (a,j,P),(b,k,Q) in combinations(S,2):
        if (a,j)!=(b,k):continue
        F=tuple(c-d for c,d in zip(P,Q))
        sign=1 if next(c for c in F if c)>0 else -1
        F=tuple(sign*c for c in F)
        # A rotation multiplies by a unit x^j modulo x^m-1.
        out.add(min(F[j:]+F[:j] for j in range(m)))
    return set().union(*(zeros(m,F) for F in out))

def ops(p,d):
    assert d in (1,2)
    if d==1:return range(p),lambda a,b:(a+b)%p,lambda a,b:a*b%p,lambda a:-a%p
    assert p==3
    return range(9),lambda a,b:(a%3+b%3)%3+3*((a//3+b//3)%3),lambda a,b:(a%3*(b%3)-(a//3)*(b//3))%3+3*((a%3*(b//3)+(a//3)*(b%3))%3),lambda a:(-(a%3))%3+3*((-(a//3))%3)

def check_uniform(kind,m,u,t,p,d,root,row):
    _,add,mul,neg=ops(p,d)
    K=[1]
    for i in range(m):K.append(mul(K[-1],root))
    assert K[-1]==1 and len(set(K[:-1]))==m
    g,h=BASE[kind][2:]
    def follow(start,path):
        assert start[0]==path[0]
        _,a,z=start
        out=[start]
        for v,w in zip(path,path[1:]):
            e=(v,w)
            assert tuple(sorted(e)) in EDGES[kind]
            if e==g:a=(a+u)%m
            if e==g[::-1]:a=(a-u)%m
            if e==h:
                z=add(z,K[a])
                a=(a+t)%m
            if e==h[::-1]:
                a=(a-t)%m
                z=add(z,neg(K[a]))
            out.append((w,a,z))
        return out
    ell,paths=row["ell"],row["paths"]
    assert ell>0 and ell&(ell-1)==0 and len(paths)==6
    assert all(len(w)==ell+1 for w in paths)
    branch={0:(paths[0][0],0,0)}
    seen={branch[0]}
    for (a,b),P in zip(combinations(range(4),2),paths):
        S=follow(branch[a],P)
        if b in branch:assert branch[b]==S[-1]
        else:
            assert S[-1] not in seen
            branch[b]=S[-1]
            seen.add(S[-1])
        I=set(S[1:-1])
        assert len(I)==ell-1 and not seen&I
        seen.update(I)
    assert len(seen)==4+6*(ell-1)

expected={(k,m,u,t) for k in BASE for m in range(5,16) for u in range(1,m) if m%u==0 for t in range(m) if gcd(gcd(u,t),m)==1}
rows={}
for key,A in DATA["profiles"].items():
    for row in A:
        m,u,t=(row[c] for c in ("m","u","t"))
        assert (key,m,u,t) not in rows
        T=[trace(key,W,m,u,t) for W in row["rows"]]
        assert T
        rows[key,m,u,t]=set.intersection(*T)
assert set(rows)==expected and len(rows)==627
replay={(r["shape"],r["q"],r["u"],r["t"],r["p"],r["x"]):r for r in DATA["uniform"]}
assert len(replay)==len(DATA["uniform"])
direct={(r["shape"],r["q"],r["u"],r["t"],r["p"],r["root"]):r for r in DATA["direct"]}
assert len(direct)==len(DATA["direct"]) and not replay.keys() & direct.keys()
residual=set()
used=set()
used_direct=set()
for k,m,u,t in sorted(rows):
    for p,f in rows[k,m,u,t]:
        d=len(f)-1
        values,add,mul,_=ops(p,d)
        count=0
        for a in values:
            v=0
            for c in f:v=add(mul(v,a),c%p)
            if v!=0:continue
            count+=1
            key=k,m,u,t,p,a
            if key in direct:
                assert d==1 and trace(k,direct[key],m,u,t,a,p)
                used_direct.add(key)
            elif key not in replay:residual.add(key)
            else:
                used.add(key)
                check_uniform(k,m,u,t,p,d,a,replay[key])
        assert count==d
assert sorted(map(tuple,DATA["residual"]))==sorted(residual)
assert used==set(replay) and used_direct==set(direct)
print(f"{len(rows)} angle profiles; {sum(not z for z in rows.values())} without exceptions; {len(used)} uniform subdivisions; {len(used_direct)} additional direct certificates; {len(residual)} unresolved individual roots")
for c in sorted(residual):print(*c)
