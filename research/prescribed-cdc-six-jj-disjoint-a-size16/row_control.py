"""Independent normalization and projected row total, using the exact census."""
import sys
from collections import defaultdict
from pathlib import Path
PROFILES=Path(sys.argv[1])
ROWS=Path(sys.argv[2])
X=[tuple(int(w,16) for w in l.split()) for l in PROFILES.read_text().splitlines()]
G=[(0,2,1,3,4),(0,1,2,4,3),(0,2,1,4,3)]
def permute(f,g):
    out=[0]*4
    for code in range(256):
        if not ((f[code//64]>>(code%64))&1): continue
        hi,lo=code>>4,code&15
        hi|=(hi.bit_count()%2)<<4
        lo|=(1^(lo.bit_count()%2))<<4
        a=sum(((hi>>j)&1)<<g[j] for j in range(5))
        b=sum(((lo>>j)&1)<<g[j] for j in range(5))
        c=(a&15)*16+(b&15)
        out[c//64]|=1<<(c%64)
    return tuple(out)
stats=defaultdict(lambda:[0]*4)
selected=[]
for l in ROWS.read_text().splitlines():
    w=l.split()
    if not (len(w)==7 and w[0]=="row"): continue
    a,s,nc,nd,nb,proj=map(int,w[1:])
    if s!=16 or X[a]>min(permute(X[a],g) for g in G): continue
    assert s==sum(x.bit_count() for x in X[a])
    selected.append(a)
    t=stats[s]
    t[0]+=1; t[1]+=not(nc and nd); t[2]+=nc*nd; t[3]+=proj
for s,t in sorted(stats.items()):
    print(s,*t)
total=[sum(x) for x in zip(*stats.values())]
assert total[:3]==[35,0,4572213411],total
print('total',*total)
print('selected',*selected)
