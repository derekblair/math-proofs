"""Read every literal physical representative, then group scan receipts by geometry."""
from itertools import combinations
from collections import Counter, defaultdict
import sys
from pathlib import Path

WANT = {'111':3600,'113':6002,'223':7824}
KEYS = {}
LABS = {}
BYLAB = {}
seen = defaultdict(int)

def flip(m):
    return frozenset(tuple(sorted((u^1,v^1))) for u,v in m)

all_edges = set(combinations(range(12),2))
for i, line in enumerate(Path(sys.argv[1]).read_text().splitlines()):
    k,*flat = map(int,line.split())
    assert len(flat) == 132
    colors = [frozenset(zip(flat[j:j+12:2],flat[j+1:j+12:2]))
              for j in range(0,132,12)]
    assert set.union(*(set(c) for c in colors)) == all_edges
    for c in colors:
        assert sorted(x for e in c for x in e) == list(range(12))
    fixed = [c for c in colors if c == flip(c)]
    moved = [c for c in colors if c != flip(c)]
    assert len(fixed) == 9 and len(moved) == 2 and flip(moved[0]) == moved[1]
    proj = {tuple(sorted((u//2,v//2))) for u,v in moved[0]}
    assert len(proj) == 6 and all(a!=b for a,b in proj)
    N = {j:set() for j in range(6)}
    for a,b in proj:
        N[a].add(b)
        N[b].add(a)
    assert all(len(n)==2 for n in N.values())
    order=[0]
    for j in range(5):
        neighbors=N[order[-1]]-set(order)
        assert neighbors
        order.append(min(neighbors))
    assert order[0] in N[order[-1]]
    loops = [sorted(u//2 for u,v in c if u//2 == v//2) for c in fixed]
    pairs = [p for p in loops if p]
    assert sorted(map(len,pairs)) == [2,2,2]
    assert sorted(x for pair in pairs for x in pair) == list(range(6))
    diffs = [abs(order.index(a)-order.index(b)) for a,b in pairs]
    key = ''.join(map(str,sorted(min(d,6-d) for d in diffs)))
    assert key in WANT and BYLAB.setdefault(k,key)==key
    LABS[i], KEYS[i] = k, key
    seen[key]+=1

assert dict(seen)==WANT and Counter(BYLAB.values())=={'111':18,'113':35,'223':30}
print('literal physical profiles', sorted(seen.items()),'skeleton populations',sorted(Counter(BYLAB.values()).items()))
for path in sys.argv[2:]:
    rows = list(map(lambda a: tuple(map(int,a.split())),Path(path).read_text().splitlines()))
    assert len(rows)==len(KEYS) and set(r[0] for r in rows)==KEYS.keys()
    c,s = defaultdict(Counter), defaultdict(lambda:[0,0,0,0])
    unresolved=[]
    for r in rows:
        i,k,typ=r[:3]
        assert len(r)==15 and k==LABS[i]
        key=KEYS[i]
        c[key][typ]+=1
        for j,val in enumerate(r[11:15]):
            s[key][j]+=val
        if r[14]:
            unresolved.append((key,i,k,r[14]))
    for key in sorted(WANT):
        assert sum(c[key].values())==WANT[key]
        print(Path(path).name,key,sorted(c[key].items()),s[key])
    if unresolved:
        print('unresolved',unresolved)
        raise SystemExit(2)
