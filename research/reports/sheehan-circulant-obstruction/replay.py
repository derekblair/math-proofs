from functools import cache
from itertools import combinations

def cyclic_count(n):
    mask=(1<<n)-1
    out=[tuple((i+x)%n for x in (1,2,-2)) for i in range(n)]
    @cache
    def count(i,visited):
        if visited==mask:
            return int(0 in out[i])
        return sum(count(j,visited|(1<<j)) for j in out[i] if not(visited>>j&1))
    ans=count(0,1)
    seen=count.cache_info().currsize
    count.cache_clear()
    return ans,seen

def constructed(n):
    A={tuple((i+1)%n for i in range(n))}
    if n%2:
        A |= {tuple((i+2)%n for i in range(n)),tuple((i-2)%n for i in range(n))}
        for m in range(n):
            # Closed interval lifted to integers: the odd offsets ascend
            # from 1 to n-2; the even offsets descend from n-1 to 2.
            w=[0]+list(range(1,n,2))+list(range(n-1,0,-2))
            w=[(i+m)%n for i in w]
            f=[-1]*n
            for a,b in zip(w,w[1:]+w[:1]): f[a]=b
            A.add(tuple(f))
    if n%3==0:
        A |= {tuple((i+(1 if i%3==phase else -2))%n for i in range(n))
              for phase in range(3)}
    assert len(A)==expected(n)
    for f in A:
        assert sorted(f)==list(range(n))
        assert all((j-i)%n in [1,2,n-2] for i,j in enumerate(f))
        i=f[0];orbit={0}
        while i not in orbit: orbit.add(i);i=f[i]
        assert i==0 and len(orbit)==n

def expected(n):
    return 1+(n+2 if n%2 else 0)+(3 if n%3==0 else 0)

def connected(n,removed):
    L=set(range(n))-set(removed)
    seen={next(iter(L))}
    stack=list(seen)
    while stack:
        i=stack.pop()
        for d in [1,2,-1,-2]:
            q=(i+d)%n
            if q in L and q not in seen:
                stack.append(q);seen.add(q)
    return seen==L

if __name__=='__main__':
    for n in range(5,22):
        k,s=cyclic_count(n)
        assert k==expected(n)
        print(f'n={n}: exactly {k} directed cycles, {s} literal DP states.')
    for n in range(5,101): constructed(n)
    print('All constructed cycles and their distinctness checked through n=100.')
    for banned in combinations(range(8),3): assert connected(8,banned)
    assert not connected(8,[1,2,6,7])
    print('Eight-vertex square: all 56 triple deletions connected; four neighbors isolate 0.')
    n=7
    F={tuple(sorted((p[i],p[(i+1)%len(p)]))) for p in [(0,2,4),(5,1,6,3)] for i in range(len(p))}
    D={(i,(i+1)%7) for i in range(7)} | F | {(j,i) for i,j in F}
    w=(0,1,2,4,5,3,6)
    assert all((a,b) in D for a,b in zip(w,w[1:]+w[:1]))
    print('Explicit second directed Hamilton cycle in the unique 3+4 complement case on seven vertices.')
