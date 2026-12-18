#!/usr/bin/env python3
from control_gamma_dp import oracle
from gamma_dp import histogram,rejecting_masks
from hashlib import sha256
from collections import Counter
from pathlib import Path
import sys
from time import monotonic
def cases(p):
    for line in p.read_text().splitlines():
        n,label,M,*X=line.split()
        n,M=int(n),int(M);X=list(map(int,X))
        assert len(X)==2*(n-1)
        yield n,label,M,list(zip(X[::2],X[1::2]))
def run(p):
    orig=monotonic();count=0;mass=0;reject=0
    for n,label,M,E in cases(p):
        t=monotonic(); A=[[] for _ in range(n)]
        for u,v in E:A[u].append(v);A[v].append(u)
        L=sum(len(a)==1 for a in A)
        B=histogram(A)
        dt=monotonic()-t
        C,Z=oracle(A,E,M)
        ot=monotonic()-t-dt
        Y=list(rejecting_masks(E,M))
        rt=monotonic()-t-dt-ot
        assert B==C and len(set(Y))==len(Y)
        assert sorted(Y)==sorted(Z)
        assert len(Y)==sum(v for (f,g),v in B.items() if n+L-1+min(f,g)>M)
        y=sha256(''.join(f'{x}\n' for x in sorted(Y)).encode()).hexdigest()
        print(label,n,L,M,sum(B.values()),len(B),len(Y),y, f'{dt:.6f}/{ot:.6f}/{rt:.6f}',flush=True)
        count+=1;mass+=sum(B.values());reject+=len(Y)
    print('bounded cases',count,'grouped labels',mass,'exact unique rejecting masks',reject,
          'PASS wall_s',round(monotonic()-orig,6),flush=True)
if __name__=='__main__':run(Path(sys.argv[1]))
