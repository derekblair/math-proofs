"""Independent direct verification of every physical roster row."""
from support_census import rows, E, edge, components
from pathlib import Path
from collections import Counter
from itertools import combinations
import sys
K12=list(combinations(range(12),2))
def flip(M):
    return tuple(sorted(tuple(sorted((u^1,v^1)))for u,v in M))
counts=Counter(); loop_counts=Counter(); hist=Counter()
seen=set()
for line in Path(sys.argv[1]).open():
    i,j,*p=map(int,line.split()); assert len(p)==132
    F=tuple(tuple(zip(p[k:k+12:2],p[k+1:k+12:2]))for k in range(0,132,12))
    canonical_payload=" ".join(map(str,p))
    assert tuple(sorted(F))==F and canonical_payload not in seen
    seen.add(canonical_payload)
    assert sorted((a,b)for M in F for a,b in M)==K12
    assert all(sorted(v for e in M for v in e)==list(range(12))for M in F)
    fixed=[M for M in F if M==flip(M)]
    moved=[M for M in F if M!=flip(M)]
    assert len(fixed)==5 and len(moved)==6 and {flip(M)for M in moved}==set(moved)
    tt=[]
    for M in moved:
        R={(u//2,v//2)for u,v in M}
        assert len(R)==6 and all(a<b for a,b in R)
        assert all(sum(v in e for e in R)==2 for v in range(6))
        tt.append(sum(edge[e] for e in R))
    tt=sorted(tt)
    assert all(tt[k]==tt[k+1]for k in (0,2,4))
    t=tuple(tt[::2])
    assert t==rows[i][0] and rows[i][2][0]=='viable'
    assert not(t[0]&t[1]&t[2])
    L=tuple(sorted(n for M in fixed if (n:=sum(u//2==v//2 for u,v in M))))
    assert L in ((6,),(2,4),(2,2,2))
    counts[i]+=1;loop_counts[L]+=1
    hist[sum(len(components(m))-1 for m in t),len(t)!=len(set(t))]+=1
for i,c in sorted(counts.items()):
    print('physical rows for support',i,c)
print('literal loop profile',sorted(loop_counts.items()))
print('literal phase-count/repeated-support types',sorted(hist.items()))
print('literal physical total',len(seen))
