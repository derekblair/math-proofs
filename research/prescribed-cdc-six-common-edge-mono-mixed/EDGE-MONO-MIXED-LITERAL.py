#!/usr/bin/env python3
from itertools import product
from pathlib import Path
from EDGE_MONO_CONTROL import unpack
import sys
code=[[]]+[[(a,b)] for a in range(5) for b in range(5) if abs(a-b)<=1]
code += [[(a,a+1),(a+1,a)] for a in range(4)]
idC={frozenset(x):i for i,x in enumerate(code)}
def build(x):
    out=[0]*16
    for row in x:
        for leaf,palette in [(3,(0,2,1,3)),(2,(0,3,1,2))]:
            z=[leaf]+[palette[q] for q in row]
            assert z[0]^z[1]^z[2]^z[3]^z[4]^z[5]==1
            k=sum(z[j]<<(2*j) for j in range(5))
            out[k>>6]|=1<<(k&63)
    return out
def cuts(c):
    out=[]
    for m in range(1,32):
        a,b=(1,0) if (m&1) else (0,1)
        R={(min(4,a+x,1+b+y),min(4,b+y,1+a+x)) for x,y in code[c[m>>1]]}
        S=frozenset(p for p in R if not any(p!=q and p[0]<=q[0] and p[1]<=q[1] for q in R))
        out.append(idC[S])
    return out
def main():
    n=0
    for s in Path(sys.argv[1]).read_text().splitlines():
        x=s.split()
        f=unpack(x)
        c=list(map(lambda z:int(z,16),x[4:20]))
        got=list(map(lambda z:int(z,16),x[20:]))
        assert got==build(f)+cuts(c)
        n+=1
    print(n,'complete Mono-thin endpoint color/cut controls')
if __name__=='__main__': main()
