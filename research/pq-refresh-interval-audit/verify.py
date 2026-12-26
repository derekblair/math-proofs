#!/usr/bin/env python3
"""Synthetic privacy-policy verification; no secret or key material is used."""
from itertools import combinations, product
from collections import deque
import random


def intervals(epochs, leaves, linked, observed):
    out = []
    for leaf in range(leaves):
        start = 0
        for i in range(epochs):
            if i+1 == epochs or (leaf,i) not in linked:
                if all((leaf,j) not in observed for j in range(start,i+1)):
                    out.append((start,i+1))
                start = i+1
    return out


def connected(epochs, edges):
    adj = [[] for _ in range(epochs+1)]
    for a,b in edges:
        adj[a].append(b); adj[b].append(a)
    seen = {0}; q = deque([0])
    while q:
        for v in adj[q.popleft()]:
            if v not in seen:
                seen.add(v); q.append(v)
    return epochs in seen


def resilience(epochs, edges):
    """Maximum number of independent unit-capacity privacy witnesses."""
    cap = [dict() for _ in range(epochs+1)]
    for a,b in edges:
        cap[a][b] = cap[a].get(b,0)+1
        cap[b][a] = cap[b].get(a,0)+1
    flow=0
    while True:
        prev={0:-1}; q=deque([0])
        while q and epochs not in prev:
            u=q.popleft()
            for v,c in cap[u].items():
                if c and v not in prev:
                    prev[v]=u; q.append(v)
        if epochs not in prev:
            return flow
        u=epochs
        while u:
            s=prev[u]
            cap[s][u]-=1;cap[u][s]+=1;u=s
        flow+=1


def rank(rows, p, ncols):
    basis={}
    for a in rows:
        a=[x%p for x in a]
        for j in range(ncols):
            if not a[j]:
                continue
            if j not in basis:
                d=pow(a[j],-1,p)
                basis[j]=[x*d%p for x in a]
                break
            u=a[j]
            a=[(x-u*y)%p for x,y in zip(a,basis[j])]
    return len(basis)


def literal_privacy(epochs, leaves, linked, observed, p):
    """Independent original share-variable row-space check."""
    n=epochs*leaves+1
    def row(m):
        a=[0]*n
        for i,x in m: a[i]+=x
        return a
    pos=lambda a,e:e*leaves+a+1
    constraints=[row([(0,-1)]+[(pos(a,e),1) for a in range(leaves)]) for e in range(epochs)]
    constraints += [row([(pos(a,e+1),1),(pos(a,e),-1)]) for a,e in linked]
    constraints += [row([(pos(a,e),1)]) for a,e in observed]
    # If an extra s-coordinate test raises the constraint rank, s can vary.
    return rank(constraints+[row([(0,1)])],p,n)>rank(constraints,p,n)


def sets_of(U):
    for mask in range(1<<len(U)):
        yield {a for j,a in enumerate(U) if mask>>j&1}


if __name__ == "__main__":
    exhaustive=0
    for epochs,leaves in [(1,4),(2,3),(3,2)]:
        U=list(product(range(leaves),range(epochs-1)))
        V=list(product(range(leaves),range(epochs)))
        for L in sets_of(U):
            for A in sets_of(V):
                E=intervals(epochs,leaves,L,A)
                ok=connected(epochs,E)
                assert all(ok==literal_privacy(epochs,leaves,L,A,p) for p in (2,3,5))
                exhaustive+=1

    random_count=0
    rng=random.Random(390501)
    for _ in range(600):
        n=rng.randrange(2,8);k=rng.randrange(2,6)
        L={(a,e) for a in range(k) for e in range(n-1) if rng.random()<.58}
        A={(a,e) for a in range(k) for e in range(n) if rng.random()<.25}
        E=intervals(n,k,L,A)
        assert all(connected(n,E)==literal_privacy(n,k,L,A,p) for p in (2,3,5))
        random_count+=1

    robust=0
    for _ in range(360):
        n=rng.randrange(2,6);k=rng.randrange(2,5)
        L={(a,e) for a in range(k) for e in range(n-1) if rng.random()<.63}
        A={(a,e) for a in range(k) for e in range(n) if rng.random()<.26}
        E=intervals(n,k,L,A)
        expected=min(sum(((mask>>a)&1)!=((mask>>b)&1) for a,b in E)
                     for mask in range(1,1<<n,2))
        assert expected==resilience(n,E)
        if len(E)<=9:
            e=next(j for j in range(len(E)+1)
                   if any(not connected(n,[edge for i,edge in enumerate(E) if i not in cut])
                          for cut in combinations(range(len(E)),j)))
            assert e==expected
        robust+=1

    # Nonmonotone witness: there is no disjoint left-to-right interval packing.
    # Shapes [0,2], [1,3], [1,2] cover the three epoch positions.
    n,k=3,3
    L={(0,0),(1,1)}
    A={(0,2),(1,0),(2,0),(2,2)}
    E=intervals(n,k,L,A)
    assert E==[(0,2),(1,3),(1,2)] and connected(n,E)
    assert not any(all(sum(l<=x<r for l,r in pack)==1 for x in range(n))
                   for j in range(1,4) for pack in combinations(E,j))
    assert resilience(n,E)==1
    A2={(0,0),(1,1)}
    assert all(sum(e==t for _,e in A2)<2 for t in (0,1))
    assert not connected(2,intervals(2,2,{(0,0),(1,0)},A2))

    # Same direct holdings and identical per-custodian exposure counts.
    # Aligning the two hidden boundaries provides one additional witness path.
    n,k=1024,3
    L=set(product(range(k),range(n-1)))
    A={(1,n-1),(2,0)}
    aligned=L-{(1,n//2-1),(2,n//2-1)}
    shifted=L-{(1,n//2-1),(2,n//2)}
    assert resilience(n,intervals(n,k,aligned,A))==2
    assert resilience(n,intervals(n,k,shifted,A))==1
    print(exhaustive, "exhaustive and", random_count, "random rank comparisons over each of GF(2), GF(3), GF(5);",robust,"robust cuts.")


def slope_audit(epochs, differences, observed):
    g=[[] for _ in range(epochs)]
    for i,j,_ in differences:
        g[i].append(j);g[j].append(i)
    read=[set() for _ in range(epochs)]
    for i,x in observed:read[i].add(x)
    remaining=set(range(epochs))
    while remaining:
        a=remaining.pop(); stack=[a]; types=set()
        while stack:
            u=stack.pop()
            types.update(read[u])
            if len(types)>1:return False
            for v in g[u]:
                if v in remaining:
                    remaining.remove(v);stack.append(v)
    return True


def literal_slope(epochs, differences, observed, p):
    n=epochs+1
    M=[]
    for a,b,x in differences:
        row=[0]*n;row[a+1]=-x;row[b+1]=x;M.append(row)
    for a,x in observed:
        row=[0]*n;row[0]=1;row[a+1]=x;M.append(row)
    return rank(M+[[1]+[0]*epochs],p,n)>rank(M,p,n)

def literal_slope(epochs,dif,obs,p):
    def make(entries):
        r=[0]*(epochs+1)
        for i,x in entries:r[i]+=x
        return r
    rows=[make([(i+1,-x),(j+1,x)]) for i,j,x in dif]
    rows += [make([(0,1),(i+1,x)]) for i,x in obs]
    return rank(rows+[make([(0,1)])],p,epochs+1)>rank(rows,p,epochs+1)



if __name__ == "__main__":
    # Independent direct-variable field-dependence control.
    C=[[1,0,1],[1,1,0],[0,1,1]]
    assert rank([a+[1] for a in C],2,4)>rank(C,2,3)
    assert rank([a+[1] for a in C],3,4)==rank(C,3,3)
    checks=0
    for p in (5,7,11):
        for _ in range(250):
            n=rng.randrange(1,8)
            obs={(i,x) for i in range(n) for x in (1,2,3) if rng.random()<.18}
            dif={(i,j,rng.randrange(1,4)) for i,j in combinations(range(n),2) if rng.random()<.25}
            assert slope_audit(n,dif,obs)==literal_slope(n,dif,obs,p)
            checks+=1
    print(checks, "distinct slope-audit comparisons; characteristic dependence control passed.")
