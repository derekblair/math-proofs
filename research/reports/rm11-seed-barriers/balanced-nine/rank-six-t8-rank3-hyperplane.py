"""Exact geometry and one-term norm checks for the 28-low, two-flip rank-three branch."""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
from subprocess import run,check_output
from tempfile import TemporaryDirectory

here=Path(__file__).resolve().parent
with TemporaryDirectory() as td:
    exe=str(Path(td)/'root')
    run(['c++','-O3','-std=c++20',str(here/'rank-six-t8-tight-root.cpp'),'-o',exe],check=True)
    lines=check_output([exe,'2','3'],text=True).splitlines()

means=defaultdict(set)
for v in product((-14,-6,2,10),repeat=4):
    mean,k=sum(v)//4,sum(x in (-6,2) for x in v)
    W=tuple(sorted(abs(sum(y*(-1)**((j&a).bit_count())
                          for j,y in enumerate(v)))//4 for a in range(1,4)))
    means[mean,k].add(W)
assert {key:A for key,A in means.items() if key[0] in (-14,-8,-2)}=={
    (-14,0):{(0,0,0)},(-8,0):{(6,6,6)},(-8,2):{(2,2,6)},
    (-8,3):{(2,2,2)},(-2,0):{(0,0,12)},(-2,2):{(0,4,8)},
    (-2,3):{(4,4,4)},(-2,4):{(0,0,4)},
}
count=Counter()
for line in lines:
    data=list(map(int,line.split()))
    Y=[data[i:i+8] for i in range(0,64,8)]
    rows=[]
    for m,p in product(range(1,8),range(2)):
        h=Counter(v for t in range(8) if (t&m).bit_count()%2==p for v in Y[t])
        if set(h)<= {-14,-8,-2}:rows.append(tuple(sorted(h.items())))
    assert len(rows)==1
    count[rows[0]]+=1
assert count=={((-8,32),):63,((-14,4),(-8,16),(-2,12)):72}

got={}
for low in (2,4,8):
    for d in range(33):
        if abs(32-3*d)!=low:continue
        for c in range(13):
            energy=(15*36+4 if low==2 else 16*36+low**2)+144*c
            if energy==32*(32+3*d):got[low]=(d,c)
assert got=={2:(10,10),4:(12,11),8:(8,8)}
print('63 flat roots, 72 mixed roots; each mixed one-term row needs ≥ 8 twelves')
