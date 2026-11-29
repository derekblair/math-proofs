from collections import Counter,deque
from core import canon,ring,completions,check

def short(n,G,s):
    A=[[] for _ in range(n)]
    for u,v in sorted(G):A[u].append(v);A[v].append(u)
    for r in range(n):
        P={r:r};D={r:0};Q=deque([r])
        while Q:
            v=Q.popleft()
            if 2*D[v]+2>s:continue
            for u in A[v]:
                if u not in P:D[u]=D[v]+1;P[u]=v;Q.append(u)
        for u in sorted(P):
            for v in A[u]:
                if v not in P or v<=u or P[u]==v or P[v]==u:continue
                if D[u]+D[v]+1>s:continue
                C=[u];W=[v]
                while C[-1]!=r:C.append(P[C[-1]])
                while W[-1]!=r:W.append(P[W[-1]])
                while len(C)>1 and len(W)>1 and C[-2]==W[-2]:C.pop();W.pop()
                cycle=C+W[-2::-1] if len(W)>1 else C
                assert len(cycle)==len(set(cycle)) and 3<=len(cycle)<=s
                E=canon(zip(cycle,cycle[1:]+cycle[:1]))
                assert E<=G and len(E)==len(cycle)
                return E

def candidates(n,G,i,d,s,stats):
    def go(A,k):
        C=short(n,A,s)
        if k==0:
            if C is None:yield from completions(n,A,d,'delete')
        elif C is not None:
            stats['branch witnesses']+=1
            for e in sorted(C):yield from go(A-{e},k-1)
        else:stats['dead early']+=1
    yield from go(G,i)

def solve(n,X,G,i,d,s,stats):
    Z=set(map(frozenset,candidates(n,G,i,d,s,stats)))
    assert frozenset(X) in Z
    P=[];R=None
    for A in sorted(Z,key=lambda x:sorted(x)):
        v,r=check(n,G,A,None,4)
        if R is not None:assert R==r
        R=r;P.append(v)
        if A==X:assert v==R
    stats['candidate predictions']+=len(P)
    P.sort()
    for u in range(n):
        if P[0][u]!=P[-1][u]:
            stats['queries']+=1;P=[v for v in P if v[u]==R[u]]
    assert P and all(v==R for v in P)

S=Counter()
for n in (6,8,10,12,14):
    X=canon(ring(n));r=n//2
    G=(X-{(0,1),(r,r+1)})|{(1,r),(0,r+1)}
    assert all(sum(v in e for e in G)==2 for v in range(n))
    solve(n,X,G,2,2,r,S)
    S['degree-invisible instances']+=1
for n,r in ((7,3),(9,4)):
    X=canon(ring(n));G=(X-{(0,1),(r,r+1)})|{(1,r),(0,r+1)}
    solve(n,X,G,2,2,n-r,S)
    S['degree-invisible instances']+=1
# Four-regular torus with two independent triangles from one actual switch.
side=5;n=side*side
def v(x,y):return (x%side)*side+y%side
X=canon((v(x,y),v(x+dx,y+dy)) for x in range(side) for y in range(side) for dx,dy in ((1,0),(0,1)))
G=(X-{(v(0,0),v(1,0)),(v(0,2),v(1,2))})|{(v(0,0),v(0,2)),(v(1,0),v(1,2))}
assert all(sum(a in e for e in G)==4 for a in range(n))
assert frozenset(X) in set(map(frozenset,candidates(n,G,2,2,3,S)))
S['four-regular recovery controls']+=1
print('PASS',dict(sorted(S.items())))
