# Explore simultaneous Frattini and central-character filtering.
from runpy import run_path
from pathlib import Path
from itertools import combinations
from collections import Counter
import json
root=Path(__file__).resolve().parent
base=root.parent/'erdos-gyarfas-petersen-graded-nonregular-transfer'/'proof_verify.py'
if not base.exists():base=root.parent/'proof_verify.py'
S=run_path(str(base));E=S['E'];step=S['step'];mul=S['mul'];inv=S['inv'];grade=S['grade']
from itertools import product
def record(w):
    I=(0,1)+(0,)*14;g=I;T=[]
    for a,b in zip(w,w[1:]):
        T.append((a,g));g=step(g,E[a,b])
    assert g==I and len(T)==64
    A={}
    for i,x in T:A[x]=inv(x)
    D=set()
    for (a,x),(b,y) in combinations(T,2):
        if a==b:
            c=mul(y,A[x]);e=mul(x,A[y])
            if c==I:return None
            D.add(min(c,e))
    C=[[],[],[]]
    for w in D:
        k=grade(w);C[k-1].append(tuple(w[i]for i in ((2,3),(5,),(9,11))[k-1]))
    return C
if __name__=='__main__':
    W=json.loads((root/"words.json").read_text());data=[c for w in W if (c:=record(w)) is not None]
    for p in (23,):
        lines=[(1,j)for j in range(p)]+[(0,1)]
        def can(C,L,F):
            a,b=F
            if any(not(x%p or y%p)for x,y in C[0]):return False
            if any(x%p==0 for (x,)in C[1]):return False
            if any((-a*x+b*y)%p==0 for x,y in C[2]):return False
            q,z=L if L else (0,0)
            n1=sum((x*z-y*q)%p==0 for x,y in C[0]) if L else 0
            n2=0 if (q*a+z*b)%p else len(C[1])
            return 2*n1+n2<p

        assert len(W)==len(data)==2
        for L,F in product([None]+lines,lines):
            assert any(can(C,L,F)for C in data),(L,F)
        print('all',(p+1)*(p+2),'stabilizer/central-character pairs verified')
