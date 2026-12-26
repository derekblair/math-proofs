"""Independent sorted character-weight domination test given correction bitmaps."""
import sys
from collections import Counter
from pathlib import Path
P=Path(sys.argv[1])
T={}
for line in P.read_text().splitlines():
    if not line.startswith('target '):continue
    _,id,m,lines,*bins=line.split()
    target=[j for j,n in enumerate(map(int,bins)) for _ in range(n)]
    assert len(target)==128 and target[0]==0
    m=int(m)
    if m in T:assert T[m]==target
    T[m]=target
H=set()
for line in sys.stdin:
    if not line.startswith('subset '):continue
    _,l,h,*_=line.split()
    H.add(int(l,16)|(int(h,16)<<64))
chi=[sum(1<<x for x in range(1,128) if (d&x).bit_count()%2) for d in range(128)]
N=Counter();good=Counter()
for h in H:
    n=h.bit_count()
    eligible=[m for m in T if m<=n]
    if not eligible:continue
    w=sorted((d&h).bit_count() for d in chi)
    for m in eligible:
        N[m]+=1
        good[m]+=all(t<=v<=t+n-m for t,v in zip(T[m],w))
assert len(H)==107541 and set(T)=={18,22}
print('rank-seven correction bitmaps',len(H))
for m in sorted(T):
    print('size',m,'eligible by cardinality',N[m],'passing sorted weight inequalities',good[m])
    assert good[m]==0
