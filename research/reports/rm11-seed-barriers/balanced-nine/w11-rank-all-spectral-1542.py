from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
from functools import lru_cache
p=Path(__file__).parent
with redirect_stdout(StringIO()):
    exec((p/'rank-eight-d160-even-spectral-code.py').read_text().split('for n in (29,27,25):')[0])
K=lru_cache(None)(K)
profiles={}
for line in (p/'w11-all-original-pair-profiles-1542.log').read_text().splitlines():
    if line.startswith("hist "):
        r,*a,x=map(int,line.split()[1:])
        profiles.setdefault(r,[]).append(a)
assert sorted(profiles)==list(range(4,10))
data=[]
C=(-1,2,2,-1,-1,2)
for f in solve(29,9,255,11):
    if sum(c*(-1)**((j if j%2==0 else 29-j)//2) for j,c in enumerate(f,9))+1 not in G:continue
    x=ext(29,9,f)
    if x is None:continue
    if f[2] and 117+sum(a*b for a,b in zip(f,C))<0:continue
    data.append((f,x[1]))
for r,L in sorted(profiles.items()):
    for z in (-1,0,1):
        rows=[]
        for h in L:
            for f,b in data:
                if z!=-1 and b!=z:continue
                c9,c10,c11=f[:3]
                if c9>sum(h[2:]):continue
                count=c10+c11
                low=max(0,count-sum(h[1:])+c9,(3*c9+2*count-54)//2)
                zero=max(0,low-h[0],count-sum(h)+c9)
                outside=max(0,count+c9-((1<<r)-1))
                rows.append((low,zero,outside,c9,count))
        assert rows
        print("rank",r,"zflag",z,"pair profiles",len(L),"spectral max nine",max(x[3] for x in rows),
            "at least",tuple(map(min,zip(*rows)))[:3],"spectral minimum ten plus eleven",min(x[4] for x in rows),flush=True)
from random import Random
from collections import Counter
g=Random(1142026)
for r,H in sorted(profiles.items()):
    basis={0,*[1<<i for i in range(r)]}
    rest=sorted(set(range(1<<r))-basis)
    for _ in range(100):
        S=basis|set(g.sample(rest,10-r))
        P=Counter(sum((x^d) in S for x in S)//2 for d in range(1,1<<r))
        assert [P[i] for i in range(1,6)] in H
print("600 independently evaluated translation-intersection controls")
