"""Construct all 15 four-port witnesses and one 178-vertex Hamiltonian graph."""
from collections import Counter
from itertools import pairwise, permutations
from petersen_replay import V, edge, mult, route

def ed(x,y):return tuple(sorted((x,y)))
def a(v):return tuple(9*v+i for i in range(5))
def b(v):return tuple(9*v+i for i in range(5,9))
X={v:[] for v in V}; Inc={};copies={}
for (v,w),k in sorted(mult.items()):
    for _ in range(k):
        e=ed(a(v)[len(X[v])],a(w)[len(X[w])])
        X[v].append(e);X[w].append(e)
        copies.setdefault((v,w),[]).append(e);Inc[e]=(v,w)
assert set(len(x) for x in X.values())=={5}
E0=set(Inc)|{ed(x,y) for v in V for x in a(v) for y in b(v)}
removed=copies[(0,1)][0]
x,y=removed
W=set(range(90))-{x};caps=tuple(b(0))+(y,)
G={e for e in E0 if x not in e}
assert len(caps)==len(set(caps))==5
assert {v:sum(v in e for e in G) for v in W}=={v:5-(v in caps) for v in W}

def path5(v,ends):
    p,q=ends;A=[z for z in a(v) if z not in ends];B=b(v)
    L=(p,B[0],A[0],B[1],A[1],B[2],A[2],B[3],q)
    return {ed(u,w) for u,w in pairwise(L)}

def profile(W,E,ports):
    A={x:set() for x in W}
    for u,v in E:A[u].add(v);A[v].add(u)
    assert all(len(A[x])==2-(x in ports) for x in W)
    P=[]
    while W:
        C={next(iter(W))};Q=list(C)
        while Q:
            for v in A[Q.pop()]-C:C.add(v);Q.append(v)
        end=ports&C;assert len(end)==2
        P.append(tuple(sorted(end)));W=W-C
    return tuple(sorted(P))

def cover(outside):
    # b=4 is a one-vertex skeleton path; all other vertices follow route a--t.
    selected={copies[edge(u,v)][0] for u,v in pairwise(route)}
    selected.update(copies[(0,4)])
    selected.add(copies[(0,5)][0])
    if not outside:selected.add(copies[(0,1)][1])
    E=set(selected)
    for v in V[1:]:
        end=[q for e in X[v] if e in selected for q in e if q in a(v)]
        if outside and v==1:end.append(y)
        assert len(end)==2
        E.update(path5(v,end))
    ac=sorted({q for p in selected for q in p if q in a(0)})
    bc=list(b(0))
    if outside:
        unselectedA,=set(a(0))-set(ac)-{x}
        for u,v in zip(ac[:2],bc[:2]):E.add(ed(u,v))
        E.update(map(lambda e:ed(*e),pairwise((ac[2],bc[3],unselectedA,bc[2]))))
        P=set(bc[:3])|{y}
    else:
        E.update(ed(u,v) for u,v in zip(ac,bc))
        P=set(bc)
    assert E<=G;assert len(profile(W,E,P))==2
    return E,P

cert={}
for outside in (False,True):
    E,P=cover(outside)
    for perm in permutations(b(0)):
        d=dict(zip(b(0),perm));f=lambda v:d.get(v,v)
        T={ed(f(u),f(v)) for u,v in E};Q=frozenset(map(f,P))
        assert T<=G
        assert len(Q)==4
        cert[Q,profile(W,T,Q)]=T
assert len(cert)==15 and all(sum(k[0]==p for k in cert)==3 for p in set(k[0] for k in cert))

# Match equal port labels across the two copies. Use different perfect pairings
# on the same four-set so alternation joins both paths into one cycle.
P=frozenset(b(0))
(_,p),(_,q),_= [k for k in cert if k[0]==P]
L,T=cert[P,p],cert[P,q]
seam={ed(z,z+90) for z in caps}
W2=W|{z+90 for z in W}
H=G|{ed(u+90,v+90) for u,v in G}|seam
S=L|{ed(u+90,v+90) for u,v in T}|{ed(z,z+90) for z in P}
assert len(W2)==178 and S<=H and len(S)==178
assert set(Counter(z for e in H for z in e).values())=={5}
assert set(Counter(z for e in S for z in e).values())=={2}
assert len(S&seam)==4
seen={next(iter(W2))};A={x:set() for x in W2}
for u,v in S:A[u].add(v);A[v].add(u)
todo=list(seen)
while todo:
    for v in A[todo.pop()]-seen:seen.add(v);todo.append(v)
assert seen==W2
if __name__=='__main__':
    print('all 15 four-port choices with literal disjoint-path certificates')
    print('5-regular 178-vertex graph, literal spanning cycle crossing the five-edge seam four times')
