from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import factorial
from random import Random

def partitions(n):
    def rec(xs, m):
        if len(xs)==n:
            yield xs
        else:
            for a in range(m+1):
                yield from rec(xs+(a,), max(m,a+1))
    yield from rec((0,),1)

def image(n, edges, p):
    ps = tuple(tuple(sorted((p[a],p[b]))) for a,b in edges)
    if any(a==b for a,b in ps): return None
    return (max(p)+1,tuple(sorted(ps)))

def deg(q):
    n,es=q
    return tuple(sum(a==i or b==i for a,b in es) for i in range(n))

@lru_cache(None)
def canon(n,es):
    ds=deg((n,es))
    parts=tuple(tuple(i for i in range(n) if ds[i]==d) for d in sorted(set(ds)))
    def transform(groups):
        p={v:i for i,v in enumerate(v for g in groups for v in g)}
        return tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in es))
    return n, min(transform(gs) for gs in product(*(permutations(g) for g in parts)))

def spectrum(n,es,base_moment=False):
    ans=Counter()
    for p in partitions(n):
        q=image(n,es,p)
        if q is None: continue
        counts=list(Counter(p).values())
        u=1
        for t in counts: u*=(-1)**(t-1)*factorial(t-1)
        if base_moment: u*=sum(t*t for t in counts)
        ans[canon(*q)]+=u
    return ans

def check_cycle(k):
    c=spectrum(k,[(i,(i+1)%k) for i in range(k)])
    p=spectrum(k+1,[(i,i+1) for i in range(k)])
    for q in p.keys()|c.keys():
        ds=deg(q)
        odd=sum(x%2 for x in ds)
        assert odd in (0,2)
        if not odd:
            assert Fraction(p[q],2) == -Fraction(sum(x*x for x in ds),4)*Fraction(c[q],2*k)
        else:
            assert not c[q] and p[q]
    print('cycle',k,'even',len(c),'odd',len(p)-len(c))
    return c,p

def split(n,es,v,allowed):
    return [(n,b) if a==v and i in allowed else (a,n) if b==v and i in allowed else (a,b)
            for i,(a,b) in enumerate(es)]

def check_base(n,es,selector):
    c=spectrum(n,es,True)
    a=Counter()
    for v in range(n):
        ix=[i for i,e in enumerate(es) if v in e]
        r=spectrum(n+1,split(n,es,v,ix[:selector(len(ix))]))
        a.update(r)
    assert {q:w for q,w in a.items() if not any(x%2 for x in deg(q))} == {q:-w for q,w in c.items()}
    print('base',n,len(es),'even',len(c),'odd',len(a)-len(c))

def direct(n,es,host,inj):
    N=len(host)
    ans=0
    for p in (permutations(range(N),n) if inj else product(range(N),repeat=n)):
        u=1
        for a,b in es: u*=host[p[a]][p[b]]
        ans+=u
    return ans

rng=Random(142)
cases={}
for k in range(3,9):
    cases[k]=check_cycle(k)
check_base(5,[(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)],lambda d:1)
check_base(5,[(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)],lambda d:d-1)
check_base(5,list(__import__('itertools').combinations(range(5),2)),lambda d:1)
for k in range(3,8):
    c,p=cases[k]
    for t in range(6):
        N=6
        A=[[0]*N for _ in range(N)]
        for i in range(N):
            for j in range(i): A[i][j]=A[j][i]=rng.randint(-2,2)
        a=direct(k,[(i,(i+1)%k) for i in range(k)],A,True)
        b=direct(k+1,[(i,i+1) for i in range(k)],A,True)
        assert a==sum(w*direct(*q,A,False) for q,w in c.items())
        assert b==sum(w*direct(*q,A,False) for q,w in p.items())
print('30 independent exact signed controls passed')
print('EULERIAN-QUOTIENT-SURGERY-COLD-PASS')
