"""Independent arithmetic check of the double-rare switch-rank factor."""
from itertools import combinations, product
from collections import Counter

MISSING = (
    [(0,1),(0,2),(0,3),(1,2),(1,3)],
    [(0,1),(0,2),(0,3),(1,4),(1,5)],
)

def rank(columns):
    pivots = {}
    for c in columns:
        while c:
            p = c.bit_length()
            if p in pivots:
                c ^= pivots[p]
            else:
                pivots[p] = c
                break
    return len(pivots)

def vector(a,b,h):
    return (h << (2*a)) ^ (h << (2*b))

def verify(edges):
    ordinary = tuple(i for i,e in enumerate(edges) if e[0]>=2)
    rare = tuple(tuple(i for i,e in enumerate(edges) if r in e) for r in (0,1))
    assert len(ordinary)==6 and all(len(R)==2 for R in rare)
    count=Counter()
    for col in product((1,2,3),repeat=10):
        raw = [vector(a,b,h) for (a,b),h in zip(edges,col)]
        d = rank(raw)
        spare = [raw[i]^raw[j] for i,j in rare if col[i]==col[j]]
        assert all(not (v & 15) for v in spare)
        ordinary_rank = rank([raw[i] for i in ordinary])
        f = 4-len(spare)+rank([raw[i] for i in ordinary]+spare)
        assert f==d
        assert (d==10) == (not spare and ordinary_rank==6)
        count[d]+=1
    assert sum(count.values())==59049
    return sorted(count.items())

if __name__=='__main__':
    pairs=list(combinations(range(6),2))
    for missing in MISSING:
        print(tuple(missing),verify([e for e in pairs if e not in missing]))
