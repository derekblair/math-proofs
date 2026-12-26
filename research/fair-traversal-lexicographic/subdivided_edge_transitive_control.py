#!/usr/bin/env python3
from collections import Counter
from fractions import Fraction as R
from itertools import combinations, permutations
from random import Random

def edge(a,b):return tuple(sorted((a,b)))
def matching(U):
    if not U:
        yield ();return
    a=U[0]
    for i,b in enumerate(U[1:],1):
        for M in matching(U[1:i]+U[i+1:]):
            yield (edge(a,b),)+M
def cycles(U):
    a=U[0]
    for V in permutations(U[1:]):
        if V[0]<V[-1]:
            C=(a,)+V
            yield frozenset(edge(C[i-1],C[i]) for i in range(len(C)))
def fixtures():
    yield 2,[(0,1)]*6,[frozenset(S) for S in combinations(range(6),4)],False
    yield 2,[(0,1)]*8,[frozenset(S) for S in combinations(range(8),6)],False
    E=list(combinations(range(7),2))
    yield 7,E,[frozenset(E.index(x) for x in C) for C in cycles(tuple(range(7)))],False
    E=[(i,j) for i in range(4) for j in range(4,8) for _ in range(2)]
    yield 8,E,[frozenset(a for a,(i,j) in enumerate(E) if P[i]==j) for P in permutations(range(4,8))],True

def fixture(n,E,orbit,avoid,rng):
    U=[tuple(i for i,e in enumerate(E) if v in e) for v in range(n)]
    k=len(U[0]); m=k//2
    assert all(len(I)==k for I in U)
    pi=R(len(orbit[0]),len(E));assert pi>=R(k-4,2*k)
    for i in range(len(E)):assert R(sum(i in S for S in orbit),len(orbit))==pi
    for S in orbit:
        assert all(len(S.intersection(I))%2==0 for I in U)
        seen={0}; q=[0]
        for a in q:
            for i,(u,v) in enumerate(E):
                b=(v if a==u else u if a==v else -1)
                if i not in S and b>=0 and b not in seen:
                    seen.add(b);q.append(b)
        assert len(seen)==n
    neighbor=[{i:next(w for w in E[i] if w!=v) for i in I} for v,I in enumerate(U)]
    actual_r=[]; factors=[]; prod_checks=0
    for v,I in enumerate(U):
        f=[]
        for C in cycles(I):
            if not avoid or all(neighbor[v][i]!=neighbor[v][j] for i,j in C):
                f.append(C)
        factors.append(f)
        r=Counter()
        for S in orbit:
            M=list(matching(tuple(i for i in I if i in S)))
            for A in M:
                for ij in A:r[ij]+=R(1,len(M)*len(orbit))
        assert all(sum(r[ij] for ij in combinations(I,2) if i in ij)==pi for i in I)
        for ij in combinations(I,2):
            assert 0<=r[ij]<=pi
            x=2*(1-r[ij]/pi)/(k-2)
            assert x==R(sum(ij in C for C in f),len(f))
            prod_checks+=1
        actual_r.append(r)

    # Line vertices are (hub, edge incidence) ports. Low stars give the
    # external matching; the other base edges lie in the high cliques.
    ports=[(v,i) for v,I in enumerate(U) for i in I]
    ix={P:i for i,P in enumerate(ports)}
    low=[edge(ix[u,i],ix[v,i])for i,(u,v) in enumerate(E)]
    high=[{edge(ix[v,i],ix[v,j]):(i,j) for i,j in combinations(I,2)} for v,I in enumerate(U)]
    base=set(low).union(*high)
    assert len(base)==k*len(ports)//2
    settings=[(0,[]),(2,[edge(i,(i+1)%m) for i in range(m)])]
    if m%2==0:settings.append((1,[(i,i+1) for i in range(0,m,2)]))
    settings.append((m-1,list(combinations(range(m),2))))
    literal=0
    for delta,H in settings:
        assert all(sum(i in e for e in H)==delta for i in range(m))
        p=R(delta,2*m*m+delta)
        q1=p/pi; q2=(k-2)*p/2
        assert q1+q2<1
        for v,I in enumerate(U):
            for ij in combinations(I,2):
                x=2*(1-actual_r[v][ij]/pi)/(k-2)
                assert q1*actual_r[v][ij]+q2*x==p
        prob=2/R(2*m*m+delta)
        assert (1-p)/(m*m)==prob
        if H: assert m*p/len(H)==prob
        for mode in ([0,1,2] if H else [0]):
            for _ in range(6):
                deleted=set()
                if mode==1:
                    S=rng.choice(orbit);deleted.update(low[i] for i in S)
                    for v,I in enumerate(U):
                        for i,j in rng.choice(list(matching(tuple(i for i in I if i in S)))):
                            deleted.add(edge(ix[v,i],ix[v,j]))
                elif mode==2:
                    for v,f in enumerate(factors):
                        deleted.update(edge(ix[v,i],ix[v,j]) for i,j in rng.choice(f))
                A=[set() for P in ports]
                for u,v in base-deleted:A[u].add(v);A[v].add(u)
                D=[len(I) for I in A]
                assert all(d in [k,k-2] for d in D)
                stack=[0]; tour=[]
                while stack:
                    v=stack[-1]
                    if A[v]:
                        u=A[v].pop();A[u].remove(v);stack.append(u)
                    else:tour.append(stack.pop())
                assert len(tour)==1+len(base-deleted) and tour[0]==tour[-1]
                paths=[]
                for v,d in enumerate(D):
                    if d==k: P=[(i,)for i in range(m)]
                    else:
                        x,y=rng.choice(H)
                        P=[(x,y) if rng.randrange(2) else (y,x)]+[(i,)for i in range(m)if i not in (x,y)]
                    rng.shuffle(P);paths.append(P)
                out=[(v,i) for v in tour[:-1] for i in paths[v].pop()]
                assert len(set(out))==len(out)==len(ports)*m
                for (v,i),(w,j) in zip(out,out[1:]+out[:1]):
                    assert edge(i,j) in H if v==w else edge(v,w) in base
                literal+=1
    return len(orbit),prod_checks,len(settings),literal

if __name__=='__main__':
    rng=Random(28722);total=[0]*4
    for f in fixtures():
        R0=fixture(*f,rng)
        total=[a+b for a,b in zip(total,R0)]
        print("hubs",f[0],"root edges",len(f[1]),"orbit, exact high pairs, fiber cases, Hamiltonian cycles:",*R0)
    print("TOTAL",*total)
