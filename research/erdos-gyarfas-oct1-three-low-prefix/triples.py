#!/usr/bin/env python3
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from random import Random
with redirect_stdout(StringIO()):
    import verify as v
F=v.F;n=len(F)
rng=Random(786215901)
triples=[]
for j in (0,1):
    X=[x for x,A in enumerate(F) if len(A)==2 and x not in (v.c,v.z,v.w) and v.col[x]==j]
    assert len(X)%3==0
    rng.shuffle(X)
    triples.extend(X[i:i+3] for i in range(0,len(X),3))
D=Path(__file__).parent
assert (D/'triples.txt').read_text()==''.join(' '.join(map(str,a))+'\n' for a in triples)
E=[(i,j) for i,A in enumerate(F) for j in A if i<j]
ex=[(n+i,j) for i,I in enumerate(triples) for j in I]
print(n+len(triples),len(E),len(ex))
for i,j in E+ex:print(i,j)
