#!/usr/bin/env python3
from functools import lru_cache
from itertools import combinations_with_replacement, product
from solve import Model, State, IndexedTerminal, Basis
import json
import sys

K=3; ALL=(1<<K)-1
P=(0,2,1,3);Q=(0,3,1,2);TAU=(0,1,3,2)
def tint(profile,permutation):
    return {tuple(permutation[x] for x in w) for w in profile}
def combine(a,b):
    out=set()
    for per1,per2 in ((P,Q),(Q,P)):
        for x,y in product(tint(a,per1),tint(b,per2)):
            out.add(tuple(p^q for p,q in zip(x,y)))
    return out

@lru_cache(None)
def flatten(t):
    v=[]
    def walk(t):
        i=len(v);v.append(t if isinstance(t,int) else None)
        if isinstance(t,int):return i,[]
        a,u=walk(t[0]);b,w=walk(t[1])
        return i,[(i,a),(i,b)]+u+w
    _,eds=walk(t)
    return tuple(v),tuple(eds)
@lru_cache(None)
def support(t):
    tt,_=flatten(t)
    return sum(1<<j for j in set(tt)-{None})
@lru_cache(None)
def profile(t):
    if isinstance(t,int):return frozenset({tuple(int(j==t) for j in range(K))})
    return frozenset(combine(profile(t[0]),profile(t[1])))
def enc(u):
    a=sum(1<<j for j,x in enumerate(u[:-1]) if x&2)
    b=sum(1<<j for j,x in enumerate(u[:-1]) if x&1)
    return a*(1<<(K-1))+b
def encode(profile):
    return sum(1<<enc(u) for u in profile)

@lru_cache(None)
def brute_cuts(t,cap):
    vs,es=flatten(t); eq=[i for i,x in enumerate(vs) if x is None]
    res=[]
    for m in range(1,1<<(K-1)):
        best=[cap,cap]
        for s in range(1<<len(eq)):
            points=[((m>>j)&1) if j is not None else 0 for j in vs]
            for j,x in enumerate(eq):points[x]=s>>j&1
            internal=sum(points[a]!=points[b] for a,b in es)
            for z in (0,1):best[z]=min(best[z],internal+(points[0]!=z))
        res.append(tuple(best))
    return tuple(res)

@lru_cache(None)
def depth(t):
    if isinstance(t,int):return 0
    u,v=t
    return max(depth(u),depth(v))+int(support(u)==ALL and support(v)==ALL)

def checks(M,C,cap):
    A=sorted(C.active,key=lambda a:(a.marks,a.height,a.loads,a.cuts))
    for q in A:
        assert support(q.tree)==q.marks
        assert encode(profile(q.tree))==q.loads
        assert brute_cuts(q.tree,cap)==q.cuts and depth(q.tree)==q.height
    return A

def period(words):
    s=set(words)
    for i in range(K):
        for j in range(i+1,K):
            if all(tuple(x^(u if k in (i,j) else 0) for k,x in enumerate(w)) in s
                   for w in s for u in (1,2)):
                return True
    return False

def join_state(a,b,ca,h):
    t=(a.tree,b.tree)
    cols=profile(t)
    if period(cols):return None
    raster=[]
    for vec1,vec2 in zip(a.cuts,b.cuts):
        row=[]
        for s in (0,1):
            row.append(min(ca,*(int(s!=j)+vec1[j]+vec2[j] for j in (0,1))))
        raster.append(tuple(row))
    return State(support(t),encode(cols),tuple(raster),h,t)

def dominate(rows,q):
    if q is None:return
    # Test dominance directly rather than using the producer's indexed predicate.
    assert any(a.marks==q.marks and a.height<=q.height and (a.loads&q.loads)==a.loads
               and all(u>=x and v>=y for (u,v),(x,y) in zip(a.cuts,q.cuts)) for a in rows)

def terminal_check(m,rows,index,mode):
    B=tuple(rows)
    if mode=="edge":
        for b in B:
            q=index.query(b.loads,0,((4-x,4-y) for x,y in b.cuts))
            naive=any(not (a.loads&b.loads) and m.geometricCutRobust(a,b) for a in B)
            assert (q is not None)==naive
            assert q is None
    else:
        for b,c in combinations_with_replacement(B,2):
            V=encode(combine(profile(b.tree),profile(c.tree)))
            r=((4-x-u,4-y-v) for (x,y),(u,v) in zip(b.cuts,c.cuts))
            q=index.query(V,m.all^(b.marks|c.marks),r)
            naive=any((a.marks|b.marks|c.marks)==m.all and not (a.loads&V) and m.geometricCutRobust(a,b,c) for a in B)
            assert (q is not None)==naive
            assert q is None

def positive_index(m,rows):
    z=IndexedTerminal(m,rows)
    for a in z.rows:
        # An exact zero-forbidden-load query at minimal cap bounds must see all
        # states supporting the chosen mark set, including the selected row.
        q=z.query(0,a.marks,((0,0) for _ in range(m.rmask)))
        assert q is not None and q.marks&a.marks==a.marks
        assert z.query((1<<m.n)-1,0,((0,0) for _ in range(m.rmask))) is None
        # Randomized-like deterministic masks test queries returning positive
        # and negative cases across ordinary, unrelated cap thresholds.
        u=(a.loads*91)&((1<<m.n)-1)
        for capreq in range(5):
            q=z.query(u,a.marks,((capreq,capreq) for _ in range(m.rmask)))
            n=any(not u&b.loads and a.marks&b.marks==a.marks and all(x>=capreq and y>=capreq for x,y in b.cuts) for b in z.rows)
            assert (q is not None)==n

class Box:
    def __init__(self,rows):self.active=rows

def parse(path):
    with open(path,encoding="utf-8") as f:data=json.load(f)
    assert data["k"]==K and set(data["bases"])=={"proper4","full3","full2"}
    t=[]
    for a,b in data["nodes"]:
        if a==-1:
            assert 0<=b<K
            t.append(b)
        else:
            assert 0<=a<len(t) and 0<=b<len(t)
            t.append((t[a],t[b]))
    result={}
    for k,V in data["bases"].items():
        rows=[]
        for q in V:
            assert 0<=q["tree"]<len(t)
            rows.append(State(q["marks"],int(q["loads"],16),tuple(map(tuple,q["cuts"])),q["height"],t[q["tree"]]))
        assert len(set(rows))==len(rows)
        result[k]=Box(rows)
    return result

cert=parse(sys.argv[1])
m=Model(K,0,0)
p=cert["proper4"];pa=checks(m,p,4)
assert all(q.marks!=ALL and q.height==0 for q in pa)
for i in range(K):dominate(pa,m.leaf(i))
for a,b in combinations_with_replacement(pa,2):
    if a.marks|b.marks!=ALL:
        dominate(pa,join_state(a,b,4,0))
terminal_check(m,pa,IndexedTerminal(m,p),"center")
for c,h in ((3,0),(2,3)):
    d=cert["full"+str(c)];A=checks(m,d,c)
    assert all(q.marks==ALL and 0<=q.height<=h for q in A)
    for a,b in combinations_with_replacement(pa,2):
        if a.marks|b.marks==ALL:
            dominate(A,join_state(a,b,c,0))
    for a,b in product(A,pa):
        dominate(A,join_state(a,b,c,a.height))
    for a,b in combinations_with_replacement(A,2):
        if 1+max(a.height,b.height)<=h:
            dominate(A,join_state(a,b,c,1+max(a.height,b.height)))
    terminal_check(m,A,IndexedTerminal(m,d),"edge" if c==3 else "center")
    positive_index(m,d)
print("Independent DAG witness, brute cuts, closed-coverage audit, and indexed/naive terminals agree.")
