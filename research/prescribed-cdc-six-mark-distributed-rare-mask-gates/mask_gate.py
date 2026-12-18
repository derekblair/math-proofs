"""Exact O(n) universal rare-offset gate on a tagged physical cubic core."""
from functools import cache, reduce
from itertools import permutations
from transfer import eval_word as _eval_word

HUES=(1,2,3)
eval_word=cache(_eval_word)

def keep(a,b):
    return sum(1<<x for x in (1,2,3) if x!=a) if b else 1

def sumset(a,b):
    q=0
    for x in range(4):
        if a>>x & 1:
            for y in range(4):
                if b>>y & 1:q |= 1<<(x^y)
    return q

XOR=tuple(tuple(sumset(a,b) for b in range(16)) for a in range(16))

def aggregate_spectrum(n,edges,rare=None):
    """All possible rare masks, each under one complete endpoint colouring.

    Tags are 0,...,n-1. Branch vertices have analogous distinct integer ids.
    Each (u,v,w) edge lists the rare/nonrare word from u towards v.
    """
    adj={}
    for i,(u,v,w) in enumerate(edges):
        R,_=eval_word(w)
        V=tuple(R[3*j+i] for i in range(3) for j in range(3))
        adj.setdefault(u,[]).append((v,R))
        adj.setdefault(v,[]).append((u,V))
    assert sorted(adj)==list(range(2*n-2))
    assert all(len(A)==(1 if u<n else 3) for u,A in adj.items())

    @cache
    def forward(u,v,h):
        # h is the chosen hue at the u endpoint. Return across the shaft
        # to the downstream component rooted at v.
        R=next(R for x,R in adj[u] if x==v)
        return frozenset(XOR[q][r]
                         for k in HUES if (q:=R[3*(h-1)+k-1])
                         for r in stem(v,u,k))

    @cache
    def stem(u,p,h):
        if u<n:return frozenset([keep(h,u==rare)])
        l,r=(v for v,_ in adj[u] if v!=p)
        return frozenset(XOR[a][b]
                         for a_h in HUES if a_h!=h
                         for a in forward(u,l,a_h)
                         for b in forward(u,r,h^a_h))

    r=n
    p,q,s=(v for v,_ in adj[r])
    return frozenset(XOR[XOR[a][b]][c]
                     for h,k,l in permutations(HUES)
                     for a in forward(r,p,h)
                     for b in forward(r,q,k)
                     for c in forward(r,s,l))

def gate(n,edges,rare=None):
    return aggregate_spectrum(n,edges,rare)=={15}

def covers(n,edges,target,rare=None):
    return all(m>>target&1 for m in aggregate_spectrum(n,edges,rare))


def literal_pendant(word):
    """Rare profile of a literal rare tag and its pendant binary word."""
    R,_=eval_word(word)
    return tuple(reduce(int.__or__,(
        XOR[R[3*(h-1)+k-1]][keep(k,True)] for k in HUES),0) for h in HUES)

def constrained_rare(n,edges,goals,rare=None):
    """Reachable rare F4 mask, conditional only on observed ordinary tag hues."""
    adj={}
    for u,v,w in edges:
        R,_=eval_word(w)
        V=tuple(R[3*j+i] for i in range(3) for j in range(3))
        adj.setdefault(u,[]).append((v,R))
        adj.setdefault(v,[]).append((u,V))

    @cache
    def arm(u,v,h):
        R=next(R for a,R in adj[u] if a==v)
        return reduce(int.__or__,(
            XOR[R[3*(h-1)+k-1]][sub(v,u,k)] for k in HUES),0)
    @cache
    def sub(u,p,h):
        if u<n:return keep(h,u==rare) if goals.get(u,h)==h else 0
        l,r=(v for v,_ in adj[u] if v!=p)
        z=0
        for a_h in HUES:
            if a_h!=h:z|=XOR[arm(u,l,a_h)][arm(u,r,h^a_h)]
        return z

    r=n
    p,q,s=(v for v,_ in adj[r])
    z=0
    for h,k,l in permutations(HUES):
        z|=XOR[XOR[arm(r,p,h)][arm(r,q,k)]][arm(r,s,l)]
    return z
