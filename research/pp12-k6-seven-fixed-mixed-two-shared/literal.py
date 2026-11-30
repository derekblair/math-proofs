"""Direct physical-edge validation for a specified mixed support."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import sys
V=list(range(12));ALL=list(combinations(V,2));E=list(combinations(range(6),2))
b=int(sys.argv[1]); cases, rows={5905:(5072,57),6354:(24952,142),28707:(10154,107)}[b]
def flip(M):
    return tuple(sorted(tuple(sorted((u^1,v^1)))for u,v in M))
profile=Counter(); supports=Counter(); keys=set(); sk=set()
for line in Path(sys.argv[2]).read_text().splitlines():
    k,*f=map(int,line.split()); assert 0<=k<rows and len(f)==132
    W=tuple(tuple(zip(f[j:j+12:2],f[j+1:j+12:2]))for j in range(0,132,12))
    assert W not in keys; keys.add(W);sk.add(k)
    assert sorted(e for c in W for e in c)==ALL
    assert all(sorted(v for e in c for v in e)==V for c in W)
    fixed=[m for m in W if flip(m)==m]
    moved=[m for m in W if flip(m)!=m]
    assert len(fixed)==7 and len(moved)==4 and {flip(m)for m in moved}==set(moved)
    proj=Counter()
    for C in moved:
        p={(u//2,v//2)for u,v in C}
        assert len(p)==6 and all(u!=v for u,v in p)
        N={v:{u for u in range(6)if tuple(sorted((u,v)))in p}for v in range(6)}
        assert all(len(T)==2 for T in N.values())
        q=sum(1<<j for j,e in enumerate(E) if e in p)
        if q==b:assert all(tuple(sorted(T))in p for T in N.values())
        else:
            assert q==1880
            walk=[0]
            while (nb:=N[walk[-1]]-set(walk)):walk.append(min(nb))
            assert len(walk)==6 and walk[0]in N[walk[-1]]
        proj[q]+=1
    assert proj=={1880:2,b:2}
    supports[tuple(sorted(proj))]+=1
    loops=tuple(sorted(n for C in fixed if (n:=sum(u//2==v//2 for u,v in C))))
    profile[loops]+=1
V0={5905:(48,1248,3776),6354:(280,5600,19072),28707:(70,1968,8116)}[b]
assert profile==dict(zip(((6,),(2,4),(2,2,2)),V0)) and len(keys)==cases and len(sk)<=rows
print('literal physical support signatures',sorted(supports.items()))
print('literal loop profiles',sorted(profile.items()))
