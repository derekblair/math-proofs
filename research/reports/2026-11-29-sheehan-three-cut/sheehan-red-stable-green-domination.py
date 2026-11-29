"""Literal red-independent green-dominating obstruction and exact small census."""
from itertools import combinations,permutations
from collections import Counter
from functools import lru_cache

def ed(a,b):return (a,b) if a<b else (b,a)
def cyc(P):return frozenset(ed(a,b) for a,b in zip(P,P[1:]+P[:1]))

def select(n,F):
    A=[1<<v for v in range(n)]
    for u,v in F:A[u]|=1<<v;A[v]|=1<<u
    return sum(all(A[v]&S for v in range(n)) for S in stables(n))
@lru_cache(None)
def stables(n):
    N=(1<<n)-1
    return tuple(S for S in range(N+1) if not S&(((S<<1)&N)|(S>>(n-1))))

def pretty(P):
    return tuple(sorted(map(len,P)))

def factors(n):
    R=cyc(tuple(range(n)))
    def go(r):
        if not r:yield ();return
        u,*W=r
        for sz in range(3,len(r)+1):
            if len(r)-sz in (1,2):continue
            for tail in combinations(W,sz-1):
                S=set(tail)
                for P in permutations(tail):
                    if P[0]>P[-1]:continue
                    Q=(u,)+P
                    if cyc(Q)&R:continue
                    for rest in go(tuple(x for x in W if x not in S)):yield (Q,)+rest
    return go(tuple(range(n)))

def insert_two(C,e,a,b):
    k=next(i for i in range(len(C)) if ed(C[i],C[(i+1)%len(C)])==e)
    return C[:k+1]+[a,b]+C[k+1:]

def families():
    C=list(range(8));H=[0,1,2,3,7,6,5,4]
    F=cyc((1,4,0,6))|cyc((2,5,3,7))
    common=[(0,1),(2,3)]
    for j in range(0,33):
        n=len(C);R=cyc(C);S=cyc(H)
        assert R.isdisjoint(F) and S!=R and S<=R|F and len(S)==n
        assert len(F)==n and len(set(C))==len(set(H))==n
        # Red parity constraints and original unbalanced green components persist.
        par={v:i%2 for i,v in enumerate(C)}
        assert sum(par[v] for v in (1,4,0,6))==1
        assert sum(par[v] for v in (2,5,3,7))==3
        if n<=16:
            conv={v:i for i,v in enumerate(C)}
            assert not select(n,[(conv[u],conv[v]) for u,v in F])
        a,b,c,d=range(n,n+4)
        C=insert_two(insert_two(C,common[0],a,b),common[1],c,d)
        H=insert_two(insert_two(H,common[0],a,b),common[1],c,d)
        F|=cyc((a,c,b,d))
        common=[ed(a,b),ed(c,d)]
    return j+1
def both_hamilton():
    # Exhaust local stable masks which hit every internal green triple.
    P=(0,2,4,1,3)
    W=[set(P[i:i+3]) for i in range(3)]
    good=[]
    for s in range(32):
        S={i for i in range(5) if s>>i&1}
        if any(i+1 in S for i in S) or any(not(S&v) for v in W):continue
        good.append(S)
    assert all(4 in S for S in good)
    A=[(S,T) for S in good for T in good if
       not(4 in S and 0 in T) and bool({1,3}&S or 0 in T) and bool({0,2}&T or 3 in S)]
    assert A==[({1,4},{2,4})]
    for m in range(1,33):
        n=5*m;Q=tuple(range(n))
        G=tuple(5*j+t for j in range(m) for t in P)
        R,F=cyc(Q),cyc(G)
        assert len(R)==len(F)==n and not R&F
        if n<=15:assert select(n,F)==0
    return 32
if __name__=='__main__':
    for n in range(5,11):
        ct=Counter();bad=Counter();first={}
        for P in factors(n):
            k=pretty(P);ct[k]+=1
            F=frozenset().union(*(cyc(Q) for Q in P))
            assert len(F)==n
            if not select(n,F):bad[k]+=1;first.setdefault(k,P)
        print(n,sorted(ct.items()),sorted(bad.items()),first,flush=True)
    print(both_hamilton(),'both-Hamilton family prefixes; exact local transition graph is the sole arc {1,4}→{2,4}')
    print(families(),'exact literal infinite-family prefixes, all with explicit second Hamilton')
