"""Independent exact orbit deletion for the two unordered ordinary sisters."""
from itertools import combinations,permutations
from collections import Counter
from pathlib import Path
import sys

def roles():
    E=tuple(e for e in combinations(range(5),2) if e not in ((0,1),(0,2)))
    A=[]
    for p in permutations(range(5)):
        M=tuple(tuple(sorted((p[a],p[b]))) for a,b in E)
        if set(M)==set(E):A.append(tuple(E.index(e) for e in M))
    assert len(A)==4
    def loc(r):return r[:4]+tuple(sorted(r[4:6]))+tuple(sorted(r[6:]))
    raw=sorted({loc(p) for p in permutations(range(8))})
    unexplored=set(raw); reps=[];count=Counter()
    assert len(raw)==10080
    for r in raw:
        if r not in unexplored:continue
        O={loc(tuple(p[i] for i in r)) for p in A}
        assert r==min(O) and O<=unexplored
        unexplored-=O
        reps.append(r);count[len(O)]+=1
    assert not unexplored and len(reps)==2532
    assert count==Counter({4:2508,2:24})
    return reps,count
def check(files):
    R,C=roles()
    for path in files:
        z=Path(path).read_text().splitlines()
        assert len(z)==233+64+2532+1
        assert [tuple(map(int,row.split())) for row in z[297:-1]]==R
    print('independent orbit deletion: 2508 size-four and 24 size-two role orbits')
if __name__=='__main__':
    check(sys.argv[1:])
