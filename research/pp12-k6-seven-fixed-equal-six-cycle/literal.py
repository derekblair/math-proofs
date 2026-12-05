from itertools import combinations
from pathlib import Path
from collections import Counter
import sys
ALL=list(combinations(range(12),2))
def flip(M):
    return tuple(sorted(tuple(sorted((u^1,v^1))) for u,v in M))
stats=Counter()
keys=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    k,*f=map(int,line.split());assert 0<=k<10 and len(f)==132
    C=tuple(tuple(zip(f[j:j+12:2],f[j+1:j+12:2]))for j in range(0,132,12))
    assert C not in keys
    keys.add(C)
    assert sorted(e for c in C for e in c)==ALL
    assert all(sorted(v for e in c for v in e)==list(range(12))for c in C)
    F=[c for c in C if flip(c)==c]; Y=[c for c in C if flip(c)!=c]
    assert len(F)==7 and len(Y)==4 and {flip(c)for c in Y}==set(Y)
    support={tuple(sorted((v,(v+1)%6))) for v in range(6)}
    assert all({(u//2,v//2)for u,v in c}==support for c in Y)
    loops=tuple(sorted(n for c in F if (n:=sum(u//2==v//2 for u,v in c))))
    stats[loops]+=1
assert stats=={(2,4):34,(2,2,2):204}
print('238 literal equal-C6 cases:', sorted(stats.items()))
