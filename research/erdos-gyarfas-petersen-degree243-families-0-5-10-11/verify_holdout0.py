from pathlib import Path
import json
from chart_forms import E, R, cover, literal_lift

D=json.loads(Path(__file__).with_name('holdout0.json').read_text())
assert tuple(D['missing'])==(7,9)
pattern=set(E)-{tuple(D['missing'])}
assert len(pattern)==14
X=cover(R[0])
W=D['embeddings']
assert len(W)==58
for k,p in W.items():
    k=int(k)
    assert 0<k<3**16 and len(p)==len(set(p))==10 and all(0<=i<90 for i in p)
    Y=literal_lift(X,tuple(k//3**j%3 for j in range(16)))
    assert all((p[a],p[b])in Y for a,b in pattern)
print('58 exact Petersen-minus-edge embeddings')
