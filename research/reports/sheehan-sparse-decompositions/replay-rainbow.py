"""Literal octagon cases independent of Lean's multiset word generator."""
from itertools import permutations,combinations

def test(k, tail):
    rep={tuple(w) for w in permutations(tail)}
    T=[q for q in combinations(range(8),3)
       if all((b-a)%8 not in (1,7) for a,b in combinations(q,2))]
    for w in rep:
        L=(0,*w)
        assert any(len({L[i] for i in q})==3 and max(L[i] for i in q)<k for q in T)
    print(len(rep),'rooted colorings, allowed colors',k)

test(3,[0,1,1,2,2,2,3])
test(4,[0,1,1,2,2,3,3])
