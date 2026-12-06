"""Exact check of sample attaining graphs using a twin-class walk search."""
from functools import lru_cache
from itertools import combinations

def check(k, D, core_edge):
    r = D-k+1
    # Two singleton large-side owners, remaining large-side vertices,
    # small-side vertices, and two twin blocks of outside vertices.
    p, q = (r-1, r-1) if core_edge else (r, min(r,k-2))
    size = (1,1,D-2,k-1,p,q)
    host = {(0,3),(1,3),(2,3),(0,4),(1,5)}
    selected = set(host)
    if core_edge:
        host.add((0,1))
        selected.add((0,1))
    else:
        host.add((4,5))
    def join(a,b): return tuple(sorted((a,b))) in host
    V = [(i,j) for i,s in enumerate(size) for j in range(s)]
    E = [(x,y) for x,y in combinations(V,2) if tuple(sorted((x[0],y[0]))) in selected]
    assert max(sum(size[j] for j in range(len(size)) if join(i,j)) for i in range(len(size))) == D
    assert all(set(a)&set(b) or any(join(x[0],y[0]) for x in a for y in b)
               for a,b in combinations(E,2))
    states = 0
    for start in range(len(size)):
        @lru_cache(None)
        def search(cur, budget, need):
            if need == 0:
                return join(cur,start)
            for j in range(len(size)):
                if budget[j] and join(cur,j):
                    left = list(budget); left[j] -= 1
                    if search(j,tuple(left),need-1): return True
            return False
        left = list(size); left[start] -= 1
        assert not search(start,tuple(left),2*k-1)
        states += search.cache_info().currsize
    assert len(E) == (k-1)*D + (2*r-1 if core_edge else min(2*r,r+k-2))
    return len(E), states

count = 0
for k in range(4,13):
    for D in range(k+1, 3*k+1):
        a, s = check(k,D,True)
        b, t = check(k,D,False)
        r = D-k+1
        want = (k-1)*D + 2*r - (D>=2*k-2)
        assert max(a,b)==want
        count += 2
        if k == 5 and 6 <= D <= 9:
            print('C10 degree', D, 'attainment', want, 'walk states', s+t)
print('Checked',count,'attaining graphs and alternate constructions')
