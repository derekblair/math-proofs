#!/usr/bin/env python3
"""Reference Gaussian binomial check for all exported noncommon local sets."""
import re, sys
from pathlib import Path
D=Path(sys.argv[1])
E={'E9':[9,14,57,119],'E15':[15,28,51,83],'E23':[23,94,111,113]}
def rank(seq):
    R={}
    for v in seq:
        while v:
            i=v.bit_length()-1
            if i not in R:R[i]=v;break
            v^=R[i]
    return len(R)
def gaussian(n,k):
    if k<0 or k>n:return 0
    a=b=1
    for j in range(k):
        a*=2**(n-j)-1;b*=2**(k-j)-1
    assert a%b==0
    return a//b
S=0
for f in sorted(D.glob('*.out')):
    r,c,k=f.stem.split('-');r=int(r);k=int(k)
    A=[0,1,2,4,8,16,32,64,*E[c]]
    cuts=[d for d in range(1,128) if min(a:=sum((x&d).bit_count()%2 for x in A),12-a)<=2]
    X=[list(map(int,x.split())) for x in re.findall(r'^KNOWN (.+)$',f.read_text(),re.M)]
    assert all(len(p)==k and len(set(p))==k for p in X)
    seed_ranks=[rank(cuts+[x^p[0] for x in p]) for p in X]
    sums=[gaussian(7-j,r-j) for j in seed_ranks]
    (lanes,rejected),=re.findall(r'support-lanes=(\d+) phase-reject=(\d+)',f.read_text())
    assert int(lanes)==sum(sums) and int(rejected)==sums.count(0)
    assert f'p=0 budget={len(X)} means=0' in f.read_text()
    S+=len(X)
    print(f.stem,len(X),sum(sums),'exact seed rank/flat counts')
assert S==21016
print('exact noncommon seed/flat checks',S)
