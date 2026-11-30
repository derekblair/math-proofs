"""All internal short pure-rare decorations up to exact rooted isomorphism."""
from itertools import permutations,combinations,product
from collections import Counter
from functools import cache
from shapes import grow,key,adj
from controls import families
from port_gate import owner_plan
from orbit_audit import type_of,centralizer,pairs
import sys

def bits(L):
    return sum(1<<i for i in L)

def dcode(E,R):
    A=[[] for _ in range(8)]
    for i,(a,b) in enumerate(E):
        k=int(i in R)
        A[a].append((b,k));A[b].append((a,k))
    @cache
    def f(v,p):
        return '('+''.join(sorted(str(k)+f(u,v) for u,k in A[v] if u!=p))+')'
    return min(f(v,-1) for v in range(8))

def does_cover(E,R):
    # independent all-mandatory criterion on actual rare edge components
    N={}
    for i in R:
        a,b=E[i]
        N.setdefault(a,set()).add(b);N.setdefault(b,set()).add(a)
    q=set(N);components=[]
    while q:
        a=next(iter(q));C={a};T=[a]
        for v in T:
            for w in N[v]:
                if w not in C:C.add(w);T.append(w)
        q-=C;components.append(C)
    def match(C):
        if not C:return True
        a=min(C)
        return any(match(C-{a,b}) for b in N[a]&C)
    return not any(match(C) for C in components)

def labels(A,V):
    # A genuine automorphism of internal core preserving rare decoration.
    for P in A:
        grp=[]
        for v in range(8):
            s=tuple(i for i,j in enumerate(V) if j==v)
            t=tuple(i for i,j in enumerate(V) if j==P[v])
            assert len(s)==len(t)
            grp.append([(s,t) for t in permutations(t)])
        for Q in product(*grp):
            p=[-1]*10
            for a,b in Q:
                for x,y in zip(a,b):p[x]=y
            yield tuple(p)

def data(lo,hi,allow_matching):
    D=grow(8)
    assert set(D)=={key(8,E) for E in families(8)} and len(D)==11
    yield_set=set();F={}; stat=Counter()
    for k,E in sorted(D.items()):
        E=sorted(tuple(sorted(e)) for e in E)
        V=tuple(v for v,L in enumerate(adj(8,E)) for _ in range(3-len(L)))
        allA=[];actions=[]
        for P in permutations(range(8)):
            I={tuple(sorted((P[a],P[b]))) for a,b in E}
            if I==set(E):
                allA.append(P)
                actions.append(tuple(E.index(tuple(sorted((P[a],P[b])))) for a,b in E))
        full={l:set() for l in range(lo,hi+1)}
        for l in range(lo,hi+1):
            brute=set()
            for r in combinations(range(7),l):
                R=frozenset(r)
                # Two independent exact gate checks.
                approved=does_cover(E,R)
                assert approved==(owner_plan([E[i] for i in R],set(range(l))) is not None)
                # Optional omit inherited four-edge matching class.
                k0=dcode(E,R)
                if k0 not in full[l]:
                    full[l].add(k0);stat[l,int(approved)]+=1
                if not allow_matching and len({v for i in R for v in E[i]})==2*l:continue
                if approved:continue
                c=dcode(E,R);brute.add(c)
                Z=bits(R)
                orbit=[bits(G[i] for i in R) for G in actions]
                if Z!=min(orbit):continue
                assert c not in yield_set
                yield_set.add(c)
                A=[p for p,h in zip(allA,orbit) if h==Z]
                T=sorted(set(labels(A,V)))
                F[c]=(E,R,V,T)
            assert brute<=yield_set
    print('complete decorated before filter by rare count and port success',sorted(stat.items()),file=sys.stderr)
    return [F[c] for c in sorted(F)]

def burnside(A):
    P=Counter(map(type_of,pairs()));Q=Counter(map(type_of,A))
    x=sum(P[t]*Q[t]*centralizer(t) for t in Q)
    assert not (x%(120*len(A)))
    return x//(120*len(A))

if __name__=='__main__':
    lo,hi=map(int,sys.argv[1:3]);D=data(lo,hi,'--matching' in sys.argv)
    count=Counter()
    for E,R,V,T in D:count[len(R)]+=burnside(T)*(1<<(17-len(R)))
    print('simple decorated shape counts',sorted(Counter(len(R) for E,R,V,T in D).items()),
          'independent role/flag checks',sorted(count.items()),file=sys.stderr)
    print(len(D))
    for E,R,V,T in D:
        for j,(a,b) in enumerate(E):print(a,b,int(j in R))
        print(*V)
        print(len(T))
        for p in T:print(*p)
