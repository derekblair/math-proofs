#!/usr/bin/env python3
"""Direct verification of the Hamming-code weighted blocks and both perturbations."""
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import sys

R=8
m=2*R-1
s=R-1
V=1<<m
def edge(x,i):
    return -1 if (x&((1<<i)-1)).bit_count()%2 else 1
syn=[0]*V
for x in range(1,V):
    b=x&(-x)
    syn[x]=syn[x^b]^b.bit_length()
eta=[int(x==0) for x in syn]
g=[sum(edge(x,i)*eta[x^(1<<i)]for i in range(m)) for x in range(V)]
assert sum(eta)==2048
assert all(sum(eta[x^(1<<i)]for i in range(m))==1-eta[x]for x in range(V))
assert all(abs(g[x])==1-eta[x]for x in range(V))
assert all(sum(edge(x,i)*g[x^(1<<i)]for i in range(m))==m*eta[x]for x in range(V))

# Lower-index bit is the heavy coordinate; this convention implements
# the signed block [[A_m,sI],[sI,-A_m]].
spin=[g[x>>1]+(-1 if x&1 else 1)*eta[x>>1]for x in range(2*V)]
assert set(spin)=={-1,1}
light=[sum(edge(x,i)*spin[x^(1<<i)]for i in range(1,m+1))for x in range(2*V)]
base=[spin[x]*(light[x]+s*spin[x^1])for x in range(2*V)]
assert Counter(base)=={R:65536}
controls={}
for e in (-1,+1):
    w=s+e
    n=m+w*w
    f=[spin[x]*(light[x]+w*spin[x^1])for x in range(2*V)]
    H=Counter(f)
    assert H==({7:61440,9:4096}if e==-1 else {7:4096,9:61440})
    mu=Fraction(sum(f),len(f))
    assert mu==Fraction(n+R*R-1,2*R)
    B=(n+mu)*2**(n-2)
    F=(n-mu)*2**(n-2)
    assert B.denominator==F.denominator==1
    print(f'n={n}: heavy={w}, {m} units, verified {len(f)} base vertices, fields={dict(sorted(H.items()))}, μ={mu}, B={B}, F={F}')
    controls[str(n)]={'heavy':w,'unit_axes':m,'fields':dict(sorted(H.items())),
                      'mean':str(mu),'positives':int(B),'negatives':int(F)}
if len(sys.argv)==2:
    Path(sys.argv[1]).write_text(json.dumps(controls,indent=2)+'\n')
