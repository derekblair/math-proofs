"""Independent descriptions of the four pure matching decorated cores."""
from itertools import permutations,product
from controls import families
from functools import cache
import sys

def adj(n,E):
    A=[[] for _ in range(n)]
    for u,v in E:A[u].append(v);A[v].append(u)
    return A

def key(n,E):
    A=adj(n,E)
    @cache
    def s(v,p):
        return '('+''.join(sorted(s(w,v) for w in A[v] if w!=p))+')'
    return min(s(v,-1) for v in range(n))

def perfect(n,E):
    A=adj(n,E)
    def f(S):
        if not S:return [()]
        v=min(S)
        return [((v,w),*T) for w in A[v] if w in S
          for T in f(S-{v,w})]
    M=f(set(range(n)))
    assert len(M)<=1
    return {tuple(sorted(e)) for e in M[0]} if M else set()

def grow(high):
    D={'()':[]}
    for n in range(1,high):
        N={}
        for E in D.values():
            for w in range(n):
                if sum(w in e for e in E)==3:continue
                F=[*E,(w,n)]
                N.setdefault(key(n+1,F),F)
        D=N
    return D

def tag_maps(E,P):
    I=set(map(lambda e:tuple(sorted(e)),E))
    for R in permutations(range(8)):
        if {tuple(sorted((R[u],R[v]))) for u,v in I}!=I:continue
        F=[()]*10
        groups=[]
        for i in range(8):
            a=tuple(j for j,w in enumerate(P) if w==i)
            b=tuple(j for j,w in enumerate(P) if w==R[i])
            assert len(a)==len(b)
            groups.append([(a,c) for c in permutations(b)])
        for J in product(*groups):
            for a,b in J:
                for u,v in zip(a,b):F[u]=v
            yield tuple(F)

def tab():
    full=grow(8)
    assert len(full)==11, len(full)
    D={s:E for s,E in full.items() if perfect(8,E)}
    assert len(D)==4
    # Second independent all-labeled code rooted by its least AHU pattern.
    P={key(8,E) for E in families(8) if perfect(8,E)}
    assert P==set(D)
    out=[]
    for s,E in sorted(D.items()):
        M=perfect(8,E)
        E=sorted(tuple(sorted(v)) for v in E)
        A=adj(8,E)
        V=tuple(i for i in range(8) for _ in range(3-len(A[i])))
        X=sorted(set(tag_maps(E,V)))
        assert len(V)==10 and X
        out.append((E,M,V,X))
    return out

if __name__=='__main__':
    D=tab()
    print(len(D))
    for E,M,V,X in D:
        for e in E:print(*e,int(e in M))
        print(*V)
        print(len(X))
        for P in X:print(*P)
