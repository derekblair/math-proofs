"""Deterministic exact-witness tests with coincident cut incidences."""
from itertools import combinations, permutations
from random import Random
from functools import lru_cache

def edge(a,b):
    return min(a,b),max(a,b)

def path(a):
    return {edge(u,v) for u,v in zip(a,a[1:])}

@lru_cache(None)
def candidates(n,shared):
    return [b for b in permutations(range(n))
            if b[0]<b[-1] and len({0,n-1}&{b[0],b[-1]})==shared
            and all(abs(u-v)>1 for u,v in zip(b,b[1:]))]

def mkpath(n,shared,rng):
    while not (choices:=candidates(n,shared)):
        n+=1
        assert n<=8
    b=list(rng.choice(choices))
    if rng.randrange(2):b.reverse()
    return list(range(n)),b

def host(shores, red_order, blue_order):
    parts=[]
    t=0
    for r,b in shores:
        parts.append(([t+x for x in r],[t+x for x in b]))
        t+=len(r)
    rx=sum((parts[j][0] for j in red_order),[])
    bx=sum((parts[j][1] for j in blue_order),[])
    R=path(rx+[rx[0]])
    B=path(bx+[bx[0]])
    if R&B:return
    assert len(R)==len(B)==t
    return R,B,t,parts

def alt(R,B,n,M):
    assert M<=R
    N=[0]*n
    D=[0]*n
    for u,v in R|B:
        N[u]|=1<<v;N[v]|=1<<u
    for u,v in M:
        D[u]|=1<<v;D[v]|=1<<u
    begin=max(range(n),key=lambda i:D[i].bit_count())
    walk=[begin]
    def find(u,prev,rest):
        one=1<<prev
        if not rest:
            if not N[u]>>begin&1 or D[u]&~(one|1<<begin) or D[begin]&~((1<<u)|(1<<walk[1])):
                return None
            E=path(walk+[begin])
            return E if E!=R else None
        avail=N[u]&rest
        while avail:
            b=avail&-avail;avail-=b
            if u!=begin and D[u]&~(one|b):continue
            v=b.bit_length()-1
            walk.append(v)
            ans=find(v,u,rest^b)
            if ans is not None:return ans
            walk.pop()
        return None
    E=find(begin,begin,((1<<n)-1)^(1<<begin))
    assert E is not None and M<=E and len(E)==n and E<=R|B and E!=R,(n,R,B,M)
    return E

rng=Random(817499)
def trials_two():
    many=slides=double=0
    for a,b in [(1,0),(0,1),(1,1),(1,2),(2,1),(2,0),(0,2),(2,2)]:
        seen=0
        for _ in range(500):
            h=host([mkpath(rng.randint(5,8),a,rng),
                    mkpath(rng.randint(5,8),b,rng)],(0,1),(0,1))
            if h is None:continue
            R,B,n,P=h
            redcut={edge(P[0][0][-1],P[1][0][0]), edge(P[1][0][-1],P[0][0][0])}
            inner=[path(U) for U,V in P]
            for c in sorted(redcut):
                M={c,rng.choice(sorted(inner[0])),rng.choice(sorted(inner[1]))}
                alt(R,B,n,M);many+=1
            for j,(U,V) in enumerate(P):
                for x in sorted({U[0],U[-1]}&{V[0],V[-1]}):
                    m=next(e for e in inner[j] if x in e)
                    other=sorted((inner[0]|inner[1])-{m})
                    alt(R,B,n,{m,*rng.sample(other,2)});slides+=1
            if max(a,b)==2:
                for two in range(2):
                    M=set(rng.sample(sorted(inner[two]),2))
                    M.add(rng.choice(sorted(inner[1-two])))
                    alt(R,B,n,M);double+=1
            seen+=1
            if seen==20:break
    print("two-shore crossing-mark witnesses",many,"boundary-slide witnesses",slides,"double-coincidence internal witnesses",double)

def trials_blocks():
    total=0
    m=0
    while total<80:
        blocks=[mkpath(rng.randint(5,7),rng.randint(0,2),rng) for _ in range(3)]
        if total%2:blocks.append(([0],[0]))
        n=len(blocks)
        red=tuple(range(n));blue=(0,*rng.sample(list(range(1,n)),n-1))
        h=host(blocks,red,blue)
        if h is None:continue
        R,B,k,parts=h
        M={rng.choice(sorted(path(U))) for U,V in parts if len(U)>1}
        alt(R,B,k,M);total+=1
        m+=sum(len(set((U[0],U[-1]))&set((V[0],V[-1]))) for U,V in parts)
    print("common-block exact witnesses",total,"coincidences including singletons",m)

trials_two()
trials_blocks()
