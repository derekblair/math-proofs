"""Abstract tag symmetries of full-rank, not physical mark automorphisms."""
from itertools import permutations, product

def tag_maps(edges):
    ordinary = {i for i,e in enumerate(edges) if e[0]>=2}
    rare = [tuple(i for i,e in enumerate(edges) if r in e) for r in (0,1)]
    assert len(ordinary)==6 and sorted(map(len,rare))==[2,2]
    all_maps = set()
    for perm in permutations(range(2,6)):
        p=(0,1,*perm)
        for flip in (False, True):
            mp = [None]*10
            for i in ordinary:
                e=tuple(sorted(p[j] for j in edges[i]))
                if flip: e=tuple(j for j in range(2,6) if j not in e)
                mp[i]=edges.index(e)
            for swap,b0,b1 in product(range(2),repeat=3):
                for k,b in enumerate((b0,b1)):
                    for j,i in enumerate(rare[k]):
                        mp[i]=rare[k^swap][j^b]
                all_maps.add(tuple(mp))
    assert len(all_maps)==384
    assert all(set(m)==set(range(10)) for m in all_maps)
    return sorted(all_maps)

if __name__ == '__main__':
    from factor import rank, MISSING
    from itertools import combinations
    O=list(combinations(range(2,6),2))
    P=list(combinations(range(6),2))
    opp=tuple(O.index(tuple(v for v in range(2,6) if v not in e)) for e in O)
    def full(x):
        return rank([(h<<(2*a))^(h<<(2*b)) for h,(a,b) in zip(x,O)])==6
    assert sum(full(x) for x in product(range(1,4),repeat=6))==300
    assert all(full(x) == full(tuple(x[j] for j in opp))
               for x in product(range(1,4),repeat=6))
    sets=[set(tag_maps([e for e in P if e not in M])) for M in MISSING]
    for group in sets:
        for p in group:
            assert all(tuple(p[q[i]] for i in range(10)) in group for q in group)
    print('729 opposite-stencil checks, 300 are rank-six, two 384-map groups closed exactly')
