"""Tiny exact controls for the multiplicity-four and four-role extension."""
from collections import Counter,defaultdict
from fractions import Fraction as Q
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
def arcs(G,o,l,g):
    # Return first/last neighbor tags, and one or two disjoint
    # temporal-position records (not necessarily disjoint vertex sets).
    if l<2*g:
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

def evaluate(R,g,stats):
    k=(g+1)//2; B=[]
    for i,P in enumerate(R):
        for j in range(0,len(P),k):
            S=P[j:j+k]
            assert len(set(S))==len(S) and 2*(len(S)-1)<g
            B.append((i,S))
    q=0; four_roles=0
    for j in range(2,5):
        u=(-1)**j*(j-1)
        for S in combinations(B,j):
            I,P=zip(*S)
            ell=telescope(P,u)
            q+=u*ell
            if j==4:
                if ell==0:stats['zero-four-feature']+=1
                if ell>0:
                    stats['positive-four-feature']+=1
                    if len(set(I))==4:four_roles+=1
    stats['cross-four-role-hits']+=four_roles
    W=sum(R,())
    H=Counter(W)
    assert max(H.values())<=4
    assert q==sum(x>=2 for x in H.values())>0
    return q,W

def parts(h,m,g):
    if m==1:
        if h>=g:yield(h,)
        return
    for a in range(g,h-(m-1)*g+1):
        for p in parts(h-a,m-1,g):yield(a,*p)

def check(name,G,g,h):
    assert 4*g<=h<5*g
    assert all(not list(brute(G,i,t)) for i in range(len(G)) for t in range(3,g))
    T=J=0; Mark=Q(0); stats=Counter()
    for o in range(len(G)):
        B=list(brute(G,o,h)); T+=len(B); J+=sum(len(set(p))==h for p in B)
        expected={w for w in B if w.count(o)>=2}; got=set()
        for m in (2,3,4):
            for L in parts(h,m,g):
                if m==2 and L[0]>L[1]:continue
                for P in product(*(arcs(G,o,l,g) for l in L)):
                    if any(P[i][1]==P[(i+1)%m][0] for i in range(m)):continue
                    R=sum((p[2] for p in P),())
                    assert 3<=len(R)<=4
                    q,w=evaluate(R,g,stats)
                    assert w.count(o)==m and w not in got
                    got.add(w)
                    stats[f'm{m}/roles{len(R)}']+=1
                    if m==2 and L[0]<L[1]:
                        v=w[L[0]:]+w[:L[0]]
                        assert v not in got;got.add(v)
                        Mark+=Q(2,m*q)
                    else: Mark+=Q(1,m*q)
        assert got==expected
    assert T-h*Mark==J and J%(2*h)==0
    print(name,'h',h,'trace',T,'simple',J//(2*h),dict(sorted(stats.items())),flush=True)
    arcs.cache_clear()
    return stats

S=Counter()
S.update(check('quadruple periodic triangle',graph(3,ring(3)),3,12))
S.update(check('quadruple periodic C4',graph(4,ring(4)),4,16))
S.update(check('quadruple bouquet',graph(9,[(0,2*j+1) for j in range(4)]+
    [(2*j+1,2*j+2) for j in range(4)]+[(2*j+2,0) for j in range(4)]),3,12))
S.update(check('four-way nonroot intersection',graph(8,[(0,1),(1,2),(2,0),(1,3),(3,0),
    (0,4),(4,5),(5,0),(0,6),(6,7),(7,0)]),3,12))
S.update(check('four-way nonroot, unequal long arcs',graph(9,[(0,1),(1,2),(2,0),(1,3),(3,0),
    (0,4),(4,5),(5,8),(8,0),(0,6),(6,7),(7,0)]),3,13))
S.update(check('three roots, one long arc',graph(9,[(0,1),(1,2),(2,0),(0,3),(3,4),(4,0),
    (0,5),(5,6),(6,0),(5,7),(7,8),(8,5)]),3,12))
S.update(check('positive simple count, chordal ring',graph(13,ring(13)+[(0,2),(5,8)]),3,13))
assert all(S[x] for x in ('cross-four-role-hits','positive-four-feature','zero-four-feature',
                         'm2/roles3','m2/roles4','m3/roles3','m3/roles4','m4/roles4'))
# Exact exponent margins for the two-long cases in the proof.
w=Q(281,100); eps=Q(9,1000); b=Q(9,5)
assert 1-(b-1)*Q(6,5)==Q(1,25)>eps
assert (3-w)/(w+1)*Q(1,5)==Q(19,1905)>eps
assert Q(1)/(w+1)>eps
print('PASS',dict(sorted(S.items())),telescope.cache_info().currsize,
      'exact rational telescopes, strict margins 1/25 and 19/1905')

def tri_exponent(*P):
    L=max(P)
    return max(L, ((w-1)*sum(P)+(3-w)*L)/(w+1))

checks=Counter()
for g in range(3,18):
    for h in range(4*g,5*g):
        cap=Q(h,2)-eps*g
        for a in range(g,h//2+1):
            b=h-a
            if a<2*g:
                v=tri_exponent(a-Q(g,2),Q(b,2),Q(b,2))
                checks['two short-long']+=1
            else:
                p,q=Q(a,2),Q(b,2)
                v=Q(9,5)*q if q<=Q(6,5)*p else tri_exponent(2*p,q,q)
                checks['two double-long']+=1
            assert v<=cap
        for L in parts(h,3,g):
            a,b,c=sorted(L)
            if c<2*g:
                v=tri_exponent(*(l-Q(g,2) for l in L));checks['three all-short']+=1
            else:
                q=Q(c,2);v=tri_exponent(a+b-g,q,q);checks['three one-long']+=1
            assert v<=cap
        for L in parts(h,4,g):
            a,b,c,d=sorted(L)
            v=tri_exponent(a+b-g,c-Q(g,2),d-Q(g,2))
            assert v<=cap
            checks['four all-short']+=1
print('PASS finite exact rational exponent diagnostics',dict(sorted(checks.items())))
