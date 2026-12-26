"""Independent physical-edge validation, without using the gauge machinery."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import sys
V=list(range(12));ALL=list(combinations(V,2));E=list(combinations(range(6),2))
def flip(M):
    return tuple(sorted(tuple(sorted((u^1,v^1)))for u,v in M))
profile=Counter()
support_signatures=Counter()
allwords=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    k,*f=map(int,line.split()); assert 0<=k<37 and len(f)==132
    W=tuple(tuple(zip(f[j:j+12:2],f[j+1:j+12:2]))for j in range(0,132,12))
    assert W not in allwords
    allwords.add(W)
    assert sorted(e for c in W for e in c)==ALL
    assert all(sorted(v for e in c for v in e)==V for c in W)
    fixed=[m for m in W if flip(m)==m]
    moved=[m for m in W if flip(m)!=m]
    assert len(fixed)==7 and len(moved)==4 and {flip(m)for m in moved}==set(moved)
    proj=Counter()
    for C in moved:
        p={(u//2,v//2) for u,v in C}
        assert len(p)==6 and all(u!=v for u,v in p)
        # A union of two triangles is exactly a matching of two disconnected complete triples.
        N={v:{u for u in range(6)if tuple(sorted((u,v))) in p}for v in range(6)}
        assert all(len(T)==2 and tuple(sorted(T)) in p for T in N.values())
        q=sum(1<<j for j,e in enumerate(E) if e in p)
        proj[q]+=1
    assert proj=={5905:2,6354:2}
    support_signatures[tuple(sorted(proj))]+=1
    loops=tuple(sorted(n for C in fixed if (n:=sum(u//2==v//2 for u,v in C))))
    profile[loops]+=1
assert profile=={(6,):20,(2,4):708,(2,2,2):2392} and len(allwords)==3120
print('literal physical support signatures',sorted(support_signatures.items()))
print('literal loop profiles',sorted(profile.items()))
