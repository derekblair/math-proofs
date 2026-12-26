from itertools import combinations, combinations_with_replacement, product
from math import comb
def masks(n,k):
    return tuple(sum(1<<x for x in xs) for xs in combinations(range(n),k))
def bounds(n,f,a,G):
    C=max(sum(bool(c&g) for g in G) for c in masks(n,f))
    A=min(sum(bool(c&g) for g in G) for c in masks(n,n-a))
    return C,A

def exact_small():
    cases=0
    for n in (3,5):
        f=(n-1)//2; opt=[]
        for m in range(1,n+1):
            for G in combinations_with_replacement(range(1,1<<n),m):
                cases+=1
                c,a=bounds(n,f,f,G)
                if c<a: opt.append((m,G))
        assert all(m==n for m,G in opt)
        want=[masks(n,1)]
        if n==3:want.append(masks(3,2)[0:1]+tuple(sorted(masks(3,2)[1:])))
        assert set(G for m,G in opt)==set(want)
        print('majority optimum',n,len(opt))
    for n,f,a in [(3,1,1),(4,1,1),(5,1,2),(6,1,2),(5,2,1),(6,2,1)]:
        count=0
        for G in combinations_with_replacement(range(1,1<<n),f+1):
            c,z=bounds(n,f,a,G); cases+=1
            good=all(g.bit_count()>a for g in G) and all(not (x&y) for x,y in combinations(G,2))
            assert (c<z)==good
            count+=good
        print('min m',n,f,a,count)
    # Majority with one additional API group: exhaustive repetition/mixture check.
    expected={(1,1,2,2,4,4),(1,2,3,4,5,6),(3,3,5,5,6,6)}
    got=set()
    for m in range(1,7):
        for G in combinations_with_replacement(range(1,8),m):
            c,a=bounds(3,1,1,G); cases+=1
            if c+1<a:
                assert m==6; got.add(G)
    assert got==expected
    print('majority with additional group opening',3,len(got))
    print('exact layout candidates',cases)

def rowrank(rows,p):
    a=[list(r) for r in rows]; k=0
    for j in range(len(a[0]) if a else 0):
        i=next((i for i in range(k,len(a)) if a[i][j]%p),None)
        if i is None:continue
        a[k],a[i]=a[i],a[k]; z=pow(a[k][j]%p,-1,p)
        a[k]=[x*z%p for x in a[k]]
        for i in range(k+1,len(a)):
            z=a[i][j]
            a[i]=[(x-z*y)%p for x,y in zip(a[i],a[k])]
        k+=1
    return k

def lagrange(x,S,j,p):
    z=1
    for b in S:
        if b!=j:z=z*(x-b)*pow(j-b,-1,p)%p
    return z

def rows(p,m,t):
    S=range(1,t+1)
    h=tuple(tuple((-lagrange(i,S,j,p) if j<=t else int(i==j))%p for j in range(1,m+1)) for i in range(t+1,m+1))
    l=tuple(lagrange(0,S,j,p) if j<=t else 0 for j in range(1,m+1))
    return h,l

def sketch():
    checks=0
    from collections import Counter
    for p,m,t in [(5,4,1),(5,4,2),(5,4,3),(5,4,4),(7,5,3),(7,5,4)]:
        h,l=rows(p,m,t)
        def ev(r,v):return sum(x*y for x,y in zip(r,v))%p
        counts=Counter()
        for v in product(range(p),repeat=m):
            sy=tuple(ev(r,v) for r in h)
            code=v[:t]+tuple((v[i]-sy[i-t])%p for i in range(t,m))
            assert all(ev(r,code)==0 for r in h)
            s=ev(l,v)
            for cc in combinations(range(1,m+1),t):
                assert sum(code[i-1]*lagrange(0,cc,i,p) for i in cc)%p==s
                checks+=1
            for cc in combinations(range(m),t-1):
                counts[(cc,tuple(v[i] for i in cc),sy,s)]+=1
        assert set(counts.values())=={1}
        assert len(counts)==comb(m,t-1)*p**m
        for k in range(m+1):
            for cc in combinations(range(m),k):
                coord=tuple(tuple(int(i==j) for i in range(m)) for j in cc)
                assert rowrank(h+coord+(l,),p)-rowrank(h+coord,p)==int(k<t)
    print('literal coset reconstructions',checks)

if __name__=='__main__':
    exact_small();sketch()
