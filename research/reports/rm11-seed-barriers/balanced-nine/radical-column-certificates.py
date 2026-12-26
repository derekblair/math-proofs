"""Replay exact Farkas certificates for the small active-column profiles.
Use --make (SciPy) to regenerate; normal verification is standard-library only.
"""
from itertools import product,combinations
from fractions import Fraction
from math import lcm
from pathlib import Path
import json,sys

def had(L):
    return tuple(sum(t*(-1)**((a&x).bit_count()%2) for x,t in enumerate(L))
                 for a in range(len(L)))
def lift(x):
    return (x+1)%3-1

types=[]
for u in product((0,1,-1),repeat=4):
    h=had(u)
    mask=sum((h[a]%3!=0)<<(a-1) for a in range(1,4))
    types.append((1,sum(bool(x) for x in u),*(x*x for x in h),
                  *(int(h[a]%3!=0) for a in range(1,4)),
                  *(h[a]*lift(h[a]) for a in range(1,4)),
                  *(int(mask==i) for i in range(8))))
V=sorted(set(types))

def aff_support_profiles():
    profiles=set()
    for r in (1,2,3):
        for b in combinations(range(1,8),r):
            U={0}
            for v in b: U|={x^v for x in U}
            if len(U)!=1<<r or any(not any(x>>i&1 for x in U) for i in range(3)):continue
            for off in range(8):
                S={x^off for x in U}
                k=64//len(S)
                profiles.add(tuple(k if i in S else 0 for i in range(8)))
    return sorted(profiles)
J=aff_support_profiles()
assert len(J)==13

O={0:((0,0),),1:((64,4),),2:((32,-4),),3:((48,-6),(48,12)),
   4:((16,4),(64,-8),(40,-20),(40,-11),(40,-2),(40,7),(40,16)),
   5:((32,None),(44,None),(56,None))}
def cases():
    for s in (3,4,5):
        for ks in ((0,1,4),(0,2,3),(1,2,2)):
            for p in product(*(O[k] for k in ks)):
                yield s,ks,p,()
    for ks in ((0,1,5),(0,2,4),(0,3,3),(1,2,3)):
        for p in product(*(O[k] for k in ks)):
            yield 5,ks,p,()
    for j in J: yield 5,(2,2,2),((32,-4),)*3,j

def column(s,ks,p,j):
    row=[64,108+2*s,8*s+2*sum(ks),*(144-2*k for k in ks),
         *(a for a,b in p),*(b for a,b in p),*j]
    idx=[i for i,x in enumerate(row) if x is not None]
    return [tuple(v[i] for i in idx) for v in V],[row[i] for i in idx]

P=Path(__file__).with_name('radical-column-farkas.json')
def make():
    from scipy.optimize import linprog
    import numpy as np
    out=[]
    for s,ks,p,j in cases():
        B,row=column(s,ks,p,j)
        r=linprog(np.zeros(len(row)),A_ub=np.array([[-x for x in v] for v in B]+[row]),
                  b_ub=[0]*len(B)+[-1],bounds=(None,None),method='highs')
        assert r.success,(s,ks,p,j)
        for M in (16,128,1024,8192):
            f=[Fraction(float(x)).limit_denominator(M) for x in r.x]
            d=lcm(*(x.denominator for x in f))
            y=[int(x*d) for x in f]
            if all(sum(x*z for x,z in zip(v,y))>=0 for v in B) and sum(x*z for x,z in zip(row,y))<0:
                out.append(y);break
        else:raise AssertionError((s,ks,p,j,r.x))
    P.write_text(json.dumps(out,separators=(',',':'))+'\n')

if '--make' in sys.argv:make()
Y=json.loads(P.read_text())
C=list(cases())
assert len(Y)==len(C)==59
for (s,ks,p,j),y in zip(C,Y):
    B,row=column(s,ks,p,j)
    assert len(y)==len(row) and all(isinstance(x,int) for x in y)
    assert all(sum(x*z for x,z in zip(v,y))>=0 for v in B)
    assert sum(x*z for x,z in zip(row,y))<0
print(len(Y),'exact Farkas exclusions: h2=5 for s=3..5, and h2=6 for s=5')
