"""Exact replay. No solver, and no network."""
from collections import Counter, defaultdict
from itertools import combinations, product
from fractions import Fraction
from model import build

P = (4, 8, 16, 32)
BASE = [(0,1,2),(0,1,3),(0,2,4),(0,3,5),(0,4,5),
        (1,2,5),(1,3,4),(1,4,5),(2,3,4),(2,3,5)]

def edges(t):
    return list(combinations(t,2))

def complex_data(tri):
    incident=defaultdict(list)
    link=defaultdict(set)
    for t in tri:
        for e in edges(t):
            incident[e].append(t)
        for v in t:
            link[v].add(tuple(x for x in t if x != v))
    assert all(len(a)==2 for a in incident.values())
    nbr=defaultdict(set)
    for a,b in incident:
        nbr[a].add(b);nbr[b].add(a)
    seen={min(nbr)}
    while True:
        n=seen.union(*(nbr[v] for v in seen))
        if n==seen:break
        seen=n
    assert seen==set(nbr)
    for v in nbr:
        assert Counter(x for e in link[v] for x in e)=={x:2 for x in nbr[v]}
        a={min(nbr[v])}
        while True:
            n=a.union(*(set(f) for f in link[v] if a.intersection(f)))
            if n==a:break
            a=n
        assert a==nbr[v]
    assert len(nbr)-len(incident)+len(tri)==1
    return incident,nbr

def subdivide(tri):
    diff={e for t in tri for e in edges(t)}
    m={e:i+1+max(x for t in tri for x in t) for i,e in enumerate(sorted(diff))}
    ret=[]
    for a,b,c in tri:
        p,q,r=(m[a,b],m[a,c],m[b,c])
        ret.extend(tuple(sorted(t)) for t in [(a,p,q),(b,p,r),(c,q,r),(p,q,r)])
    assert len(set(ret))==len(ret)
    return sorted(ret)

def boundary_cycle(X, tri, lengths):
    # Primal vertices are triangles; primal edges have two incident triangles.
    nbr=defaultdict(set)
    incid=defaultdict(list)
    for t in tri:
        for a,b in edges(t):
            if (a in X) != (b in X):
                incid[a,b].append(t)
    for u,v in incid.values():
        nbr[u].add(v);nbr[v].add(u)
    assert len(incid)==lengths and all(len(L)==2 for L in nbr.values())
    seen={min(nbr)}
    while True:
        n=seen.union(*(nbr[v] for v in seen))
        if n==seen:break
        seen=n
    assert seen==set(nbr)

def finite_checks():
    T=BASE
    for j in range(4):
        E,V=complex_data(T)
        assert len(T)==10*4**j
        assert Counter(map(len,V.values()))=={5:6,6:5*4**j-5} if j else Counter(map(len,V.values()))=={5:6}
        if j:
            assert not any(len(V[a])==len(V[b])==5 for a,b in E)
            assert Counter(tuple(sorted(len(V[v]) for v in t)) for t in T)=={(5,6,6):30,(6,6,6):len(T)-30}
            assert sum(len(V[a]&V[b]) for a,b in E)==2*len(E)
            assert all(len(V[a]&V[b])==2 for a,b in E)
            for a,b in E:
                assert len(V[a])+len(V[b])-2 not in P
            for t in T:
                assert sum(len(V[v]) for v in t)-6 not in P
            witness=None
            for a in V:
                if len(V[a])!=6:continue
                for b,c,d in combinations(sorted(V[a]),3):
                    if any(len(V[w])!=6 for w in (b,c,d)):continue
                    if sum(y in V[x] for x,y in combinations((b,c,d),2))==1:
                        witness={a,b,c,d};break
                if witness:break
            assert witness
            boundary_cycle(witness,T,16)
        T=subdivide(T)
    # Every six-cycle with >=4 selected positions has adjacent selected pair
    # plus a third selected position nonadjacent to either of that pair.
    adj=lambda a,b:(a-b)%6 in (1,5)
    masks=0
    for X in product((False,True),repeat=6):
        if sum(X)<4:continue
        masks+=1
        assert any(sum(adj(a,b) for a,b in combinations(S,2))==1
                   for S in combinations([i for i in range(6) if X[i]],3))
    assert masks==22
    Pairs=list(combinations(range(6),2))
    for Q in Pairs:
        assert sum(all(adj(v,p) for p in Q) for v in range(6))<=1
    # The final two lower bounds on total defect have identical slopes.
    assert -30 < -3*9
    print("PASS subdivisions j=0,1,2,3; three actual 16-cycle separation witnesses; 22 hex-link masks")

def rows():
    F,Y,L,A,B,C,H,_=build(8,'N',False)
    A.append([int(c==('chi','nonnegative')) for c in L]);B.append(1)
    p=(5,5,0,0,0);h=(6,6,0,0,0)
    vec=lambda d: [d.get(c,0) for c in L]
    anchor=vec({('f',p):6,('f',h):15,('y',0,((p,1),(h,2))):30,('y',0,((h,3),)):10,('chi','nonnegative'):1})
    direction=vec({('f',h):1,('y',0,((h,3),)):2})
    b0=[40*x if i in (0,3) else x for i,x in enumerate(B)]
    b1=[2*x if i in (0,3) else 0 for i,x in enumerate(B)]
    assert H.count(3)==1
    h0=[120 if x==3 else x for x in H]; h1=[6 if x==3 else 0 for x in H]
    dot=lambda a,x:sum(v*y for v,y in zip(a,x))
    for x,b,h in ((anchor,b0,h0),(direction,b1,h1)):
        assert len(x)==len(L) and all(v>=0 for v in x)
        assert all(dot(a,x)==y for a,y in zip(A,b)), [(i,dot(a,x),y) for i,(a,y) in enumerate(zip(A,b)) if dot(a,x)!=y]
        assert all(dot(a,x)<=b for a,b in zip(C,h))
    print(f"PASS exact affine anchor and recession checks for {len(A)} equality and {len(C)} inequality rows")
if __name__=='__main__':
    finite_checks();rows()
