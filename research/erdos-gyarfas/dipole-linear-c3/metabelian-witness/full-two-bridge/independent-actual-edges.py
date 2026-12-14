"""Separate exact C4/C8/C16 checks on literal two-bridge permutation graphs."""
from collections import defaultdict, Counter
from itertools import product

def search(A, B, V, mod, orbits, roots):
    def plus(p, k):
        i,x=p
        return (i,x+k if mod is None else (x+k)%mod)
    def invV(y):
        # V is explicitly signed translation on the orbit map.
        i,x=y
        j=orbits.index(i)
        e,c=V[j]
        return (j, (e*(x-c)) if mod is None else (e*(x-c))%mod)
    def nbr(t,p):
        i,x=p
        if t==0:return [(1,p),(1,plus(p,A[i])),(3,p)]
        if t==1:return [(0,p),(0,plus(p,-A[i])),(2,invV(p))]
        if t==2:
            e,c=V[i]; q=(orbits[i],e*x+c if mod is None else (e*x+c)%mod)
            return [(3,p),(3,plus(p,B[i])),(1,q)]
        if t==3:return [(2,p),(2,plus(p,-B[i])),(0,p)]
        raise AssertionError(t)
    for n in (4,8,16):
        for root in roots:
            E=defaultdict(list)
            def dfs(path):
                p=path[-1]
                if len(path)==1+n//2:
                    U=set(path[1:-1])
                    for Q,W in E[p]:
                        if not (U&W):
                            return path+Q[-2:0:-1]
                    E[p].append((path[:],U));return
                for z in nbr(*p):
                    if z not in path:
                        q=dfs(path+[z])
                        if q is not None:return q
            q=dfs([root])
            if q is not None:
                assert len(q)==n==len(set(q))
                assert all(q[(j+1)%n] in nbr(*z) for j,z in enumerate(q))
                return n
    raise RuntimeError((A,B,V,mod,orbits,roots))

counts=Counter()
for n in range(2,41):
    for b,o,c in product((-1,1),(-1,1),range(n)):
        roots=[(t,(0,x)) for t in range(4) for x in range(n)]
        h=search([1],[b],[(o,c)],n,[0],roots)
        counts[('finite preserved',h)]+=1
for n in range(2,33):
    for b1,b2,o1,o2,c in product((-1,1),(-1,1),(-1,1),(-1,1),range(n)):
        roots=[(t,(i,0)) for t in range(4) for i in range(2)]
        h=search([1,1],[b1,b2],[(o1,c),(o2,2*c//3%n)],n,[1,0],roots)
        counts[('finite moved',h)]+=1
for b,o,c in product((-1,1),(-1,1),range(-32,33)):
    roots=[(t,(0,x)) for t in range(4) for x in (0,1,c)]
    h=search([1],[b],[(o,c)],None,[0],roots)
    counts[('infinite preserved',h)]+=1
for b1,b2,o1,o2,c in product((-1,1),(-1,1),(-1,1),(-1,1),range(-5,6)):
    roots=[(t,(i,0)) for t in range(4) for i in range(2)]
    h=search([1,1],[b1,b2],[(o1,c),(o2,2*c//3)],None,[1,0],roots)
    counts[('infinite moved',h)]+=1
for k,v in sorted(counts.items()):print(*k,v)
print('PASS',sum(counts.values()),'literal two-bridge instances')
