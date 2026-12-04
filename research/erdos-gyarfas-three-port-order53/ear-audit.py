import json, subprocess
from math import comb
from itertools import product
from pathlib import Path
p=subprocess.check_output(['python3','full-ear-ports-orbits.py'],text=True)
assert p==Path('FULL-EAR-PORT-ORBITS.log').read_text()
reps={int(a[0]):set(map(int,a[3:])) for a in map(str.split,p.splitlines())}
# Reflection across the ear's roots preserves plus/minus, exchanges the
# two non-ear matching pairs, and sends the kth child to the kth child.
B=[[12],[13,14],[15,16],[17],[18,19],[20,21]]
def core(l,r):
    return {tuple(sorted(e)) for e in [*((i,(i+1)%6) for i in range(6)),*((i,i+6) for i in range(6)),(6,9),*((i+6,b) for i in range(6) for b in B[i]),*list(zip(B[1],B[2]))[:l],*list(zip(B[4],B[5]))[:r]]}
f=[0]*22
for i in range(6):
    j=(-i)%6
    f[i]=j;f[i+6]=j+6
    for a,b in zip(B[i],B[j]): f[a]=b
assert sorted(f)==list(range(22))
assert {tuple(sorted((f[a],f[b]))) for a,b in core(1,2)}==core(2,1)
R={};tot=[0,0,0]
for d in ('ear-plain','ear-cached'):
 for fn in Path(d).glob('*.log'):
    z=json.loads(fn.read_text());assert not z['capped'] and not z['witness'] and len(z['rows'])==1
    a=z['rows'][0];k=tuple(a[i] for i in ('mL','mR','t'));lo,hi,n=(a[i] for i in ('first','past','ordinal'))
    l,r,t=k
    assert n==comb(5,t)*sum(comb(10-l-r,3-t-u) for u in range(4-t))
    assert 0<=lo<hi<=n and hi-lo==a['seeds']==z['seeds']
    S=R.setdefault(k,set()); add=set(range(lo,hi));assert not(S&add);S.update(add)
    for j,s in enumerate(('seeds','nodes','lookups')):tot[j]+=z[s]
for l,r,t in product(range(3),range(3),range(4)):
 k=(l,r,t); n=comb(5,t)*sum(comb(10-l-r,3-t-u) for u in range(4-t))
 if t<3 and (l,r)==(2,1): assert k not in R
 elif t<3 and (l,r)==(2,2): assert R[k]==reps[t]
 else: assert R[k]==set(range(n))
print('ear slots replayed',len(R),'reflection-collapsed slots',3,'totals',tot)
