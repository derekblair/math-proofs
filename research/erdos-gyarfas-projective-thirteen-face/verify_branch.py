"""Exact certificate verifier for absence of a feasible integer F >= 26."""
from fractions import Fraction
from collections import Counter
import json
from pathlib import Path
from model import cases,w,N

def forest():
    accum={}
    for x in sorted(Path('.').glob('GLOBAL-EXACT-*.jsonl')):
        for line in x.read_text().splitlines():
            t,r=json.loads(line)
            k=tuple(t)
            assert k not in accum
            accum[k]=r
    return accum

ctr=Counter()
def verify(node,U,B,E,T,depth=0):
    assert type(node) is list
    if len(node)==5:
        _,i,q,lo,hi=node
        assert node[0]=='b' and type(i) is int and 0<=i<N
        assert type(q) is int
        e=[0]*N; e[i]=1
        ctr['branch']+=1
        ctr['depth']=max(ctr['depth'],depth+1)
        verify(lo,U+[e],B+[q],E,T,depth+1)
        verify(hi,U+[[-x for x in e]],B+[-q-1],E,T,depth+1)
        return
    assert len(node)==2 and node[0]=='f'
    _,raw=node
    y={i:Fraction(k) for i,k in raw}
    assert len(y)==len(raw) and all(type(i) is int and 0<=i<len(U)+len(E) for i in y)
    assert all(x>=0 for i,x in y.items() if i<len(U))
    R=U+E; J=B+T
    assert sum(J[i]*x for i,x in y.items())<=-1
    lhs=[Fraction(0)]*N
    for i,x in y.items():
        for j,k in enumerate(R[i]):
            if k:lhs[j]+=k*x
    assert min(lhs)>=0
    ctr['leaf']+=1

f=forest()
for t,U,B,E,T in cases():
    verify(f.pop(t),U+[[-x for x in w]],B+[-26],E,T)
    ctr['root']+=1
assert not f
print(dict(sorted(ctr.items())), 'all integral cases excluded at F >= 26')
