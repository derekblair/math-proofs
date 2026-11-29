from itertools import combinations
from random import Random
from collections import Counter

def descriptors(a,b):
    for i in range(len(a)):
        for j in range(len(b)):
            if a[i]!=b[j]: continue
            na={a[k] for k in (i-1,i+1) if 0<=k<len(a)}
            nb={b[k] for k in (j-1,j+1) if 0<=k<len(b)}
            if not na&nb: yield (i,j,1,1)
            for s in (-1,1):
                if i and 0<=j-s<len(b) and a[i-1]==b[j-s]:continue
                t=1
                while i+t<len(a) and 0<=j+s*t<len(b) and a[i+t]==b[j+s*t]:t+=1
                if t>1:yield i,j,t,s

def subset_value(B,C,z):
    parent={(i,j):(i,j) for i,a in enumerate(B) for j in range(len(a))}
    def f(x):
        while x!=parent[x]: x=parent[x]
        return x
    for a,b,(i,j,t,s) in C:
        for k in range(t):parent[f((a,i+k))]=f((b,j+s*k))
    return z**sum(v>=2 for v in Counter(map(f,parent)).values())

def verify(B,z):
    C=[]
    for (i,a),(j,b) in combinations(enumerate(B),2):
        opts=list(descriptors(a,b)); common=set(a)&set(b)
        assert len(opts)==bool(common)
        if opts:
            p,q,t,s=opts[0]
            assert set(a[p:p+t])==common and all(a[p+k]==b[q+s*k] for k in range(t))
            C.append((i,j,opts[0]))
    n=len(C)
    V=[subset_value(B,[v for i,v in enumerate(C) if (x>>i)&1],z) for x in range(1<<n)]
    for i in range(n):
        for m in range(1<<n):
            if (m>>i)&1:V[m]-=V[m^(1<<i)]
    expected=z**sum(v>=2 for v in Counter(sum(B,())).values())
    assert sum(V)==expected
    return n

rng=Random(63); sizes=Counter()
# Unique simple paths in random trees, allowing reversal and truncation.
for k in range(240):
    A=[[] for _ in range(14)]
    for i in range(1,len(A)):
        j=rng.randrange(i);A[i].append(j);A[j].append(i)
    def path(x,y,prev=-1):
        if x==y:return (x,)
        for u in A[x]:
            if u!=prev:
                q=path(u,y,x)
                if q:return (x,)+q
        return ()
    B=tuple(path(rng.randrange(len(A)),rng.randrange(len(A))) for _ in range(5))
    sizes[verify(B,2+k%5)]+=1
assert verify(((0,1,2),(2,1,0),(1,),(3,1),(1,4),(7,8)),3)==10
# Non-tree pathology: disconnected overlap, excluded by true girth.
assert len(list(descriptors((0,1,2),(0,3,2))))==2
print('PASS 241 exact Möbius/interval controls; random true overlap counts:',sorted(sizes.items()))
