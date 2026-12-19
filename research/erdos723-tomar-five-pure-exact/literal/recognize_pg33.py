"""Find and check literal incidence isomorphism from the chart-00 survivor to PG(3,3)."""
from itertools import combinations,product
from pathlib import Path
import sys
rows=[tuple(map(int,z.split())) for z in Path(sys.argv[1]).read_text().splitlines()[1:131]]
actual=set(map(frozenset,rows))
def joins(lines):
    J={}
    for line in lines:
        assert len(line)==4
        for p in combinations(sorted(line),2):
            assert p not in J
            J[p]=line
    assert len(J)==780
    return J
J=joins(actual)
def norm(v):
    a=next(x for x in v if x)
    return tuple(x*a%3 for x in v)
P=tuple(v for v in product(range(3),repeat=4) if any(v) and next(w for w in v if w)==1)
id={v:i for i,v in enumerate(P)}
G={}
for u,v in combinations(P,2):
    l=frozenset(id[w] for w in (u,v,norm(tuple((a+b)%3 for a,b in zip(u,v))),norm(tuple((a-b)%3 for a,b in zip(u,v)))))
    i,j=sorted((id[u],id[v]));G[i,j]=l
target=set(G.values());assert len(target)==130 and G==joins(target)
def join(T,a,b):return T[tuple(sorted((a,b)))]
def plane(a,b,c):
    l=join(J,a,b)
    if c in l:return frozenset()
    return frozenset().union(*(join(J,c,x) for x in l))
A=None
for U in combinations(range(40),4):
    S=[plane(*I) for I in combinations(U,3)]
    if any(not t for t in S) or any(U[j] in S[3-j] for j in range(4)):continue
    available=set(range(40))-set().union(*S)
    if available:
        A=U+(min(available),);break
assert A
B=tuple(id[tuple(int(j==i) for j in range(4))] for i in range(4))+(id[(1,1,1,1)],)
def propagate(mp):
    def fill(a,b):
        if a in mp:assert mp[a]==b
        else:
            assert b not in mp.values()
            mp[a]=b
    try:
        while True:
            known={}
            for a,b in combinations(mp,2):
                S=join(J,a,b);T=join(G,mp[a],mp[b])
                if S in known:assert known[S]==T
                else:known[S]=T
            assert len(set(known.values()))==len(known)
            n=len(mp)
            for S,T in known.items():
                X=S-set(mp);Y=T-set(mp.values())
                assert len(X)==len(Y)
                assert {mp[x] for x in S if x in mp}<=T
                if len(X)==1:fill(next(iter(X)),next(iter(Y)))
            for (S,T),(U,V) in combinations(known.items(),2):
                I=S&U;K=T&V
                assert len(I)==len(K)
                if I:fill(next(iter(I)),next(iter(K)))
            if len(mp)==n:break
        if n==40:
            assert {frozenset(mp[x] for x in l) for l in actual}==target
            return mp
        _,X,Y=min((len(X),sorted(X),sorted(Y)) for S,T in known.items()
                  if (X:=S-set(mp)) and (Y:=T-set(mp.values())))
        for t in Y:
            ans=propagate({**mp,X[0]:t})
            if ans:return ans
    except AssertionError:
        return None
mp=propagate(dict(zip(A,B)))
assert mp is not None
assert len(mp)==40
assert {frozenset(mp[x] for x in l) for l in actual}==target
print("PASS literal isomorphism to PG(3,3), all 130 lines")
for a in sorted(mp):print(a,*P[mp[a]])
