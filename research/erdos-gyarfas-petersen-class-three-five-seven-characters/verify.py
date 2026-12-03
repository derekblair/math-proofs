from pathlib import Path
from itertools import product
from runpy import run_path
import json
root=Path(__file__).resolve().parent
source=root.parent/'erdos-gyarfas-petersen-class-three-primes-eleven-plus'/'verify.py'
if not source.exists():source=root.parent/'lie-small-publish'/'verify.py'
S=run_path(str(source))
P=[S['loadword'](w)for w in json.loads((root/'words.json').read_text())]
assert all(a is not None for a in P)
P=[(a,S['projected'](a,7))for a in P]
D=[(1,t)for t in range(7)]+[(0,1)]
bad={((1,0),(0,1)),((1,6),(1,1)),((0,1),(1,0))}
for L,F in product([None]+D,D):
    if (L,F) in bad:continue
    assert any(S['case'](a,b,L,F,7)for a,b in P),(L,F)
print('69/72 local Lie models certified')
P5=[S['loadword'](w)for w in json.loads((root/'words5.json').read_text())]
assert all(a is not None for a in P5)
Q5=[(a,S['projected'](a,5))for a in P5]
D5=[(1,t)for t in range(5)]+[(0,1)]
bad5={((1,0),(0,1)),((1,1),(1,4)),((1,2),(1,2)),((1,3),(1,3)),((1,4),(1,1)),((0,1),(1,0))}
for L,F in product([None]+D5,D5):
    if (L,F) in bad5:continue
    assert any(S['case'](a,b,L,F,5)for a,b in Q5),(L,F)
print('36/42 local Lie models certified at prime five')
run_path(str(root/'theta.py'),run_name='__main__')
