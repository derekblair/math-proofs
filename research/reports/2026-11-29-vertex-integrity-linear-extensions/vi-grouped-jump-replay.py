#!/usr/bin/env python3
"""Exact grouped gap-volume jump moments, checked against literal extensions."""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, comb, prod
from random import Random


def closure(n,E):
    A=[set() for _ in range(n)]
    for u,v in E:A[u].add(v)
    for k in range(n):
        for u in range(n):
            if k in A[u]:A[u]|=A[k]
    assert all(i not in A[i] for i in range(n))
    return A


def covers(n,E):
    A=closure(n,E)
    return frozenset((u,v) for u in range(n) for v in A[u] if not any(v in A[w] for w in A[u]))


def components(n,E,S):
    R=set(range(n))-set(S)
    while R:
        V={min(R)}
        while True:
            W=V|{v for a,b in E if a not in S and b not in S
                 for u,v in ((a,b),(b,a)) if u in V}
            if W==V:break
            V=W
        yield tuple(sorted(V))
        R-=V


def all_orders(V,E,first=None):
    bits={v:frozenset(u for u,w in E if w==v) for v in V}
    def go(R,p):
        if not R:
            yield p
            return
        for x in R:
            if not (bits[x]&R) and (p or first is None or x==first):
                yield from go(R-{x},p+(x,))
    return go(frozenset(V),())


def edgesets(edges):
    ordered=tuple(sorted(edges))
    for k in range(len(ordered)+1):
        yield from combinations(ordered,k)


def path_choice(T):
    return len({a for a,b in T})==len(T)==len({b for a,b in T})


def quotient(V,E,T):
    assert path_choice(T)
    nxt=dict(T); indeg={b for a,b in T}; mp={}; first={}
    for x in V:
        if x not in indeg:
            cur=x
            first[x]=x
            while cur is not None:
                assert cur not in mp
                mp[cur]=x
                cur=nxt.get(cur)
    assert len(mp)==len(V)
    AA={(mp[u],mp[v]) for u,v in E if (u,v) not in T}
    assert not any(a==b for a,b in AA)
    return mp,AA


def canonical(C,roots,E):
    anchor={x:i for i,x in enumerate(roots)}
    R=set(C); rel=[(a,b) for a,b in E if (a in R and b in R|set(roots)) or (b in R and a in set(roots))]
    best=None
    for c in permutations(C):
        ix=anchor|{x:len(roots)+i for i,x in enumerate(c)}
        p=tuple(sorted((ix[u],ix[v]) for u,v in rel))
        tup=((len(C),p),c)
        best=tup if best is None else min(best,tup)
    return best


def gap_volume(V,E,order,force_first=False):
    s=len(order); P=defaultdict(Q)
    for gaps in product(range(1 if force_first else 0,s+1),repeat=len(V)):
        gs=dict(zip(V,gaps))
        # even levels are open gaps, odd levels are fixed core vertices.
        levels={u:2*z for u,z in gs.items()}|{u:2*i+1 for i,u in enumerate(order)}
        if any(levels[u]>levels[v] for u,v in E):continue
        pieces=[[u for u in V if gs[u]==j] for j in range(s+1)]
        vals=tuple(map(len,pieces)); f=Q(1)
        for C in pieces:
            H={(u,v) for u,v in E if u in C and v in C}
            f*=Q(sum(1 for _ in all_orders(C,H)),factorial(len(C)))
        if f:P[vals]+=f
    return P


def mul(A,B):
    out=defaultdict(Q)
    for (i,g),a in A.items():
        for (j,h),b in B.items():
            out[i+j,tuple(x+y for x,y in zip(g,h))]+=a*b
    return out


def regular_poly(comp,roots,E,cm,order,force):
    R=set(comp); inner={(u,v) for u,v in E if u in R and v in R}
    ext={(u,v) for u,v in E if (u in R and v in roots) or (v in R and u in roots)}
    result=defaultdict(Q)
    for T in edgesets(inner):
        if not path_choice(T):continue
        mp,A=quotient(comp,inner,T)
        mp=mp|cm
        E2=A|{(mp[x],mp[y]) for x,y in ext}
        for alpha,c in gap_volume(tuple(set(mp[x] for x in R)),E2,order,force).items():
            result[len(T),alpha]+=c
    return result


def moments(n,E,anchors,first=None):
    roots=tuple(sorted(set(anchors)|({first} if first is not None else set())))
    rt=set(roots)
    types={}
    cc=list(components(n,E,rt))
    for C in cc:types[C]=canonical(C,roots,E)
    mult=Counter(t for t,cs in types.values())
    owner={x:C for C in cc for x in C}; invroot={x:i for i,x in enumerate(roots)}
    ext={(u,v) for u,v in E if u in rt or v in rt}
    records={}
    counts=Counter()
    for S in edgesets(ext):
        if not path_choice(S):continue
        touched={}
        for a,b in S:
            if a not in rt:
                C=owner[a]; stub=(invroot[b],0)
                touched[C]=min(touched.get(C,stub),stub)
            if b not in rt:
                C=owner[b]; stub=(invroot[a],1)
                touched[C]=min(touched.get(C,stub),stub)
        groups=tuple(sorted(touched,key=touched.get))
        mark=tuple(types[C][0] for C in groups)
        # Canonical local labels use a fixed representative order per real component.
        code={x:(-1,invroot[x]) for x in rt}
        for i,C in enumerate(groups):
            for j,x in enumerate(types[C][1]):code[x]=(i,j)
        key=mark,tuple(sorted((code[a],code[b]) for a,b in S))
        counts[key]+=1
        records.setdefault(key,(groups,S))
    total=Counter()
    for key,(groups,chosen_ext) in records.items():
        marked=Counter(key[0])
        expected=prod(prod(range(mult[t]-j+1,mult[t]+1)) for t,j in marked.items())
        assert counts[key]==expected
        V=tuple(sorted(rt|{u for C in groups for u in C})); VV=set(V)
        inner={(u,v) for u,v in E if u in VV and v in VV and u not in rt and v not in rt}
        core=inner|{(u,v) for u,v in ext if u in VV and v in VV}
        normal=[C for C in cc if C not in groups]
        for T in edgesets(inner):
            picked=tuple((*chosen_ext,*T))
            if not path_choice(picked):continue
            cm,A=quotient(V,core,picked)
            if first is not None and cm[first]!=first:continue
            BV=tuple(set(cm.values()))
            for order in all_orders(BV,A,first):
                P={(len(picked),(0,)*(len(BV)+1)):Q(1)}
                for C in normal:
                    Qs=regular_poly(C,rt,E,cm,order,first is not None)
                    P=mul(P,Qs)
                for (j,g),c in P.items():
                    assert len(BV)+sum(g)==n-j
                    total[j]+=expected*c*prod(factorial(x) for x in g)
    hist=[0]*(n+1)
    for j,v in total.items():
        assert v.denominator==1
        for h in range(j+1):
            hist[h]+=int(v)*comb(j,h)*(-1)**(j-h)
    return hist,len(records)


def reference(n,E,first=None):
    hist=[0]*(n+1)
    for word in all_orders(range(n),E,first):
        hist[sum((u,v) in E for u,v in zip(word,word[1:]))]+=1
    return hist


def main():
    rng=Random(245232); cases=patterns=0; firstchecks=0
    for n in range(1,8):
        for j in range(20):
            p=list(range(n));rng.shuffle(p)
            E=covers(n,{(u,v) for u,v in combinations(p,2) if rng.random()<0.32})
            anchors=set(rng.sample(range(n),rng.randrange(min(3,n)+1)))
            for first in (None,rng.randrange(n)):
                h,g=moments(n,E,anchors,first)
                assert h==reference(n,E,first),(n,E,anchors,first,h,reference(n,E,first))
                cases+=1;patterns+=g;firstchecks+=first is not None
    # Explicit repeated connected components (the falling factorial matters).
    for k in [2,3]:
        n=1+2*k; E=frozenset((x,x+1) for x in range(1,n,2))|frozenset((0,x) for x in range(1,n,2))
        h,g=moments(n,E,{0})
        assert h==reference(n,E)
        cases+=1;patterns+=g
    print(f'{cases} exact grouped jump histograms, {firstchecks} first-label checks, {patterns} canonical cross patterns')


if __name__=='__main__':
    main()
