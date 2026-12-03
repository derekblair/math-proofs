"""Rebuild every small-prime slope certificate from the literal edge paths."""
from pathlib import Path
import json
from itertools import combinations
from collections import defaultdict
from math import gcd
from runpy import run_path
here=Path(__file__).resolve().parent
base=here.parent/'erdos-gyarfas-nonregular-petersen-class-two/verify.py'
if not base.exists():
    base=here.parent/'publish/verify.py'
S=run_path(str(base))
shape=S['packet'];mul=S['mul'];inv=S['inv']
R=json.loads((here/'small-primes.json').read_text())
A=defaultdict(set)
for w in R:
    p=w['p'];m=w['m'];M=w['D']
    V,close=shape(w)
    assert len(V) in (32,64)
    assert close[:2]==(0,0) and (close[2]%m==0 if m else close[2]==0)
    slopes=defaultdict(lambda:defaultdict(set))
    for (a,x),(b,y)in combinations(V,2):
        if a!=b:
            continue
        d,e,h=mul(y,inv(x))
        if d==e==0:
            assert h%M != 0
            continue
        assert d%p or e%p
        k=gcd(d,e)*(1 if (d,e)>(0,0)else -1)
        assert gcd(k,M)==1
        u,v=d//k,e//k
        a,b=u%p,v%p
        z=pow(a or b,-1,p)
        slopes[(a*z%p,b*z%p)][u,v].add((2*h-d*e)*pow(2*k,-1,M)%M)
    for s in [(1,t)for t in range(p)]+[(0,1)]:
        if sum(len(t)for t in slopes[s].values())<M:
            A[w['name'],p,m,M].add(s)
names='t1:2:2 t2:2:2 t1:2:3 t2:2:4 t1:3:6 t2:2:5 t1:4:4 t2:3:3 b1:3:3 b3:4:4 ladder barbell1 barbell2'.split()
extras='t1:3:6 t2:2:5 ladder barbell1 barbell2'.split()
for name in names:
    for p,m,M in [(5,5,5),(5,0,25),(5,0,5)]+([(7,0,7)]if name in extras else []):
        assert len(A[name,p,m,M])==p+1,(name,p,m,M)
print(len(R),'literal dyadic words; every missing p=7 slope and all 5-primary slopes verified')
