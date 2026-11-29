"""Exact segmented-word and multiplicity controls for any fixed ratio."""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from math import comb
from itertools import combinations,product
from functools import lru_cache

def graph(n,E):
    G=[set() for _ in range(n)]
    for a,b in E:
        assert a!=b and b not in G[a]
        G[a].add(b);G[b].add(a)
    return tuple(tuple(sorted(x)) for x in G)
def ring(n):return [(i,(i+1)%n) for i in range(n)]

def raw(G,o,l,avoid):
    def go(p):
        if len(p)==l+1:
            yield p;return
        for v in G[p[-1]]:
            if (not avoid or v!=o) and (len(p)<2 or v!=p[-2]):
                yield from go(p+(v,))
    yield from go((o,))
def brute(G,o,h):
    return (p[:-1] for p in raw(G,o,h,False) if p[-1]==o and p[1]!=p[-2])

@lru_cache(None)
def arcs(G,o,l,g,full):
    # Return first/last neighbor tags, and one or two disjoint
    # temporal-position records (not necessarily disjoint vertex sets).
    if full:
        assert l<2*g
        return [(p[1],p[-2],(p[:-1],)) for p in raw(G,o,l,False)
                if p[-1]==o and o not in p[1:-1]]
    B=defaultdict(list)
    for p in raw(G,o,l//2,True):B[p[-1]].append(p)
    Z=[]
    for q in raw(G,o,(l+1)//2,True):
        for p in B[q[-1]]:
            if p[-2]!=q[-2]:Z.append((p[1],q[1],(p[:-1],q[:0:-1])))
    return Z

@lru_cache(None)
def features(p,t):
    return {min(q,q[::-1]) for i in range(len(p)-t+1) for q in [p[i:i+t]]}

@lru_cache(None)
def telescope(P,u):
    ell=len(set.intersection(*(set(p) for p in P)))
    ans=Q(1)
    def f(i):return Q(0) if i<0 else Q(2)**(u*i)-1
    for t in range(1,min(map(len,P))+1):
        same=len(set.intersection(*(features(p,t) for p in P)))
        assert same==max(ell-t+1,0)
        ans+=same*(f(t)-2*f(t-1)+f(t-2))
    assert ans==Q(2)**(u*ell)
    return ell

def evaluate(R,g,stats,explicit=False):
    k=(g+1)//2; B=[]
    for i,P in enumerate(R):
        for j in range(0,len(P),k):
            S=P[j:j+k]
            assert len(set(S))==len(S) and 2*(len(S)-1)<g
            B.append((i,S))
    W=sum(R,())
    H=Counter(W)
    if explicit:
        for j in range(2,len(B)+1):
            for S in combinations(B,j):
                I,P=zip(*S)
                ell=telescope(P,(-1)**j*(j-1))
                if ell:stats['cross-role-hit-'+str(len(set(I)))]+=1
    q=sum(sum((-1)**j*(j-1)*comb(m,j) for j in range(2,m+1)) for m in H.values())
    assert q==sum(x>=2 for x in H.values())>0
    return q,W

def parts(h,m,g):
    if m==1:
        if h>=g:yield(h,)
        return
    for a in range(g,h-(m-1)*g+1):
        for p in parts(h-a,m-1,g):yield(a,*p)

def check(name,G,g,h):
    assert all(not list(brute(G,i,t)) for i in range(len(G)) for t in range(3,g))
    T=J=0; Mark=Q(0); stats=Counter()
    for o in range(len(G)):
        B=list(brute(G,o,h)); T+=len(B); J+=sum(len(set(p))==h for p in B)
        expected={w for w in B if w.count(o)>=2}; got=set()
        for m in range(2,h//g+1):
            for L in parts(h,m,g):
                i=min(range(m),key=L.__getitem__)
                pick=i if L[i]<2*g else -1
                for P in product(*(arcs(G,o,l,g,j==pick) for j,l in enumerate(L))):
                    if any(P[i][1]==P[(i+1)%m][0] for i in range(m)):continue
                    R=sum((p[2] for p in P),())
                    assert len(R)==2*m-(pick>=0)
                    q,w=evaluate(R,g,stats)
                    assert w.count(o)==m and w not in got
                    got.add(w)
                    stats[f'm{m}/roles{len(R)}']+=1
                    Mark+=Q(1,m*q)
        assert got==expected
    assert T-h*Mark==J and J%(2*h)==0
    print(name,'h',h,'trace',T,'simple',J//(2*h),dict(sorted(stats.items())),flush=True)
    arcs.cache_clear()
    return stats

S=Counter()
for h in (15,18,21):
    S.update(check('periodic triangle',graph(3,ring(3)),3,h))
S.update(check('periodic square',graph(4,ring(4)),4,20))
S.update(check('positive simple cycle',graph(15,ring(15)+[(0,2)]),3,15))
G=graph(6,[(0,1),(1,2),(2,0),(1,3),(3,0),(0,4),(4,5),(5,0)])
S.update(check('diamond plus triangle',G,3,15))
A=((1,2,0,4,5,0,1),(1,3,0,4,5,0,1),(1,2,0,4,5,0,1))
assert all(all(y in G[x] for x,y in zip(a,a[1:])) for a in A)
R=tuple(p for a in A for p in (a[:3],a[3:-1]))
q,w=evaluate(R,3,S,True)
assert q==5 and w.count(0)==6 and S['cross-role-hit-6']>0
assert all(S[x] for x in ('m5/roles9','m6/roles11','m7/roles13','m2/roles4'))
# Mixing base and edited half records can invalidate the path-overlap identity.
# The signed expression is formal for mixed terms, which cancel before using it.
p=(0,1,2);q=(0,2)
assert len(set(p)&set(q))==2
assert 1+len(features(p,1)&features(q,1))==3!=2**2
print('PASS',dict(sorted(S.items())),telescope.cache_info().currsize,
      'exact rational telescopes and explicit mixed-record nonidentity')
