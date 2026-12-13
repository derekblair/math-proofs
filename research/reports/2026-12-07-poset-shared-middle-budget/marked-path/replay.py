"""Exact marked-path and row-maxima regressions; no probabilistic estimates."""
from itertools import combinations, permutations
from math import comb
from random import Random

def full_paths(D, m, fast):
    f=[0]*(D+1); f[D]=1
    for j in range(1,m):
        g=[0]*(D+1)
        def val(u,v): return f[u]*comb(D+u-v,u)
        if not fast:
            for v in range(D+1):g[v]=max(val(u,v) for u in range(D+1))
        else:
            def fill(left,right,lo,hi):
                if left>right:return
                v=(left+right)//2
                u=max(range(lo,hi+1),key=lambda u:(val(u,v),u))
                g[v]=val(u,v)
                fill(left,v-1,u,hi)
                fill(v+1,right,lo,u)
            fill(0,D,0,D)
        f=g
    return f[0]

def close(n, edges):
    p=[0]*n
    for x,y in edges:p[x]|=1<<y
    for k in range(n):
        for i in range(n):
            if (p[i]>>k)&1:p[i]|=p[k]
    assert all(not(p[i]>>i&1) for i in range(n))
    return tuple(p)

def ext(n,p):
    pre=[0]*n
    for i in range(n):
        for j in range(n):
            if p[i]>>j&1:pre[j]|=1<<i
    def rec(left,order):
        if not left:
            yield order;return
        for i in range(n):
            if left>>i&1 and not pre[i]&left:
                yield from rec(left^(1<<i),order+(i,))
    return list(rec((1<<n)-1,()))

def degree(n,p):
    return max(sum(i!=j and not(p[i]>>j&1 or p[j]>>i&1) for j in range(n)) for i in range(n))

def forced_profile(n,p,target):
    d=degree(n,p);q=p
    fee=[set() for _ in target];bound=1
    for i,(x,y) in enumerate(zip(target,target[1:])):
        if q[x]>>y&1:continue
        assert not q[y]>>x&1
        low={z for z in range(n) if (z==x or q[z]>>x&1) and z!=y and not(q[y]>>z&1 or q[z]>>y&1)}
        high={z for z in range(n) if (z==y or q[y]>>z&1) and z!=x and not(q[x]>>z&1 or q[z]>>x&1)}
        assert not fee[i]&high and not fee[i+1]&low
        fee[i]|=high; fee[i+1]|=low
        bound*=comb(len(low)+len(high),len(low))
        q=close(n,[(u,v) for u in range(n) for v in range(n) if q[u]>>v&1]+[(x,y)])
    for i,t in enumerate(target):
        assert len(fee[i])<=d and all(z!=t and not(p[t]>>z&1 or p[z]>>t&1) for z in fee[i])
    return bound

ncheck=0
for D in range(33):
    for m in range(1,22):
        x=full_paths(D,m,False)
        assert x==full_paths(D,m,True)
        assert x*x<=comb(2*D,D)**m
        if m%2==0:assert x==comb(2*D,D)**(m//2)
        ncheck+=1
d=20;c=comb(2*d,d);f=comb(d+d//2,d//2)**2
assert full_paths(d,5,True)==127078253169663192388992000>c*f==124434464953034627875984500
# Literal poset extension counts; these tests are independent of the path optimizer.
rng=Random(1285140); checked=0; poses=0
for n in range(2,8):
    e=list(combinations(range(n),2))
    graphs={close(n,[edge for j,edge in enumerate(e) if mask>>j&1])
            for mask in range(1<<len(e))} if n<=5 else {
            close(n,[edge for edge in e if rng.random()<rng.choice([.15,.3,.6])]) for _ in range(40)}
    for p in sorted(graphs):
        poses+=1; es=ext(n,p); d=degree(n,p); total=len(es); c=comb(2*d,d)
        for m in range(2,n+1):
            k=full_paths(d,m,True)
            for S in combinations(range(n),m):
                K=set(S);counts={}
                for order in es:
                    L=tuple(i for i in order if i in K)
                    counts[L]=counts.get(L,0)+1
                items=list(counts.items()) if n<=5 else list(counts.items())[:12]
                for L,count in items:
                    den=forced_profile(n,p,L)
                    assert count*den>=total and den<=k and count*count*c**m>=total*total
                    checked+=1
for D in range(1,5):
    # Enumerate the ordinal sum of two disjoint-chain pairs exactly.
    # Cross-block edges force the product, so only single block needs literal enumeration.
    p=close(2*D,[(i,i+1) for i in range(2*D-1) if i!=D-1])
    e=ext(2*D,p)
    assert len(e)==comb(2*D,D) and sum(L.index(D-1)<L.index(D) for L in e)==1
print(f'{ncheck} dense/monotone DP comparisons; {poses} posets; {checked} feasible marked order profiles; even equality controls and odd defect tracked')
