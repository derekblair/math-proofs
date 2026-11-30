"""Verify integer/rational certificates without SciPy or floating point."""
from fractions import Fraction as F
from collections import Counter
from model import cases,w,N
from pathlib import Path
import json
x={}
for f in sorted(Path('.').glob('CERT-*.json')):
    g=json.loads(f.read_text()); assert not (set(x)&set(g)); x.update(g)
tab=Counter()
for tag,U,B,E,T in cases():
    key=','.join(map(str,tag)); typ,raw=x.pop(key)
    assert typ in ('upper','infeasible')
    v={i:F(s)for i,s in raw}
    assert len(v)==len(raw) and all(isinstance(i,int) and 0<=i<len(U)+len(E) for i in v)
    assert all(y>=0 for i,y in v.items() if i<len(U))
    lhs=[sum((U+E)[i][j]*v[i]for i in v)for j in range(N)]
    assert all(p>=q for p,q in zip(lhs,w if typ=='upper' else [0]*N))
    cap=sum((B+T)[i]*v[i]for i in v)
    assert cap<=(F(259,10) if typ=='upper' else -1)
    tab[typ]+=1
assert not x
print(dict(sorted(tab.items())), 'all upper face-count bounds <= 259/10')
