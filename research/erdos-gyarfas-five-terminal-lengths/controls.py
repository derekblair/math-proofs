from itertools import combinations
from random import Random
from scout3 import D
from cover4rings import catalog as literal
from cover4rings_fast import catalog,search

R=Random(4096)
samples=[(3,4,5,9),(3,4,6,12),(3,4,7,13),(3,4,14,29),(14,15,16,32),(15,16,30,56)]
for _ in range(70):
    L=R.randint(8,23)
    A=tuple(sorted(R.sample(range(2,L),3)))
    if any((L-v)%2 for v in A): samples.append((*A,L))
def signature(t):
    return (t.V,t.W,tuple(sorted(t.K)),t.stem,tuple(t.split))
def cleared(t):
    for i,j in combinations(range(len(t.V)),2):
        h=t.W[i]+t.W[j]+(t.stem if (i in t.split)!=(j in t.split) else 0)
        if D(h+t.V[j]-t.V[i]): return False
    return True
for S in samples:
    parents=literal(S)
    expect={signature(t) for t in parents if not t.W or cleared(t)}
    assert {signature(t) for t in catalog(S)}==expect,S
    # For restricted gap replay, the retained catalog is exactly the
    # representative set whose independent power line can cross a root.
    roots=tuple(sorted(R.sample(range(S[-1]),2)))
    assert {signature(t) for t in catalog(S,roots)}=={t for t in expect if any(a<=r<b for a,b in t[2] for r in roots)}, (S,roots)
assert search((3,4,6,7), controls=True, required=(0,3))[0]
print('Direct/translated catalog agreement on',len(samples),'spectra (including restricted root support); positive partial-cover control')
