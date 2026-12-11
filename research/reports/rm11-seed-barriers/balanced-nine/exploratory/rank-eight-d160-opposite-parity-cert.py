#!/usr/bin/env python3
"""Check the zero-pair opposite mask by exact Walsh/Möbius congruences."""
from itertools import product
from pathlib import Path
import sys

P=(6,-2,-10,-18)
def value_domains(u,s):
    return {s*(a-b)//8 for a,b in product(P,repeat=2) if a+b==2*u}

def certificate(dom,odd):
    parities=[{v%2 for v in D} for D in dom]
    assert all(len(U)==1 for U in parities)
    residues=[{v%4 for v in D} for D in dom]
    base=[min(r) for r in residues]
    varying=sum(1<<i for i,r in enumerate(residues) if len(r)==2)
    equations={}
    pivots={}
    for M in range(64):
        d=M.bit_count()
        if d<2:continue
        face=[x for x in range(64) if x&M==x]
        D=sum((-1)**((M^x).bit_count())*base[x] for x in face)
        wanted=(-1)**d*(1<<(d-2))*sum(odd>>x&1 for x in range(64) if x&M==M)
        if (D-wanted)%2:
            return (0,[M])
        if d<3:continue
        A=sum(1<<x for x in face)&varying
        b=((D-wanted)//2)&1
        equations[M]=(A,b)
        proof=1<<M
        while A:
            k=A.bit_length()-1
            if k not in pivots:
                pivots[k]=(A,b,proof)
                break
            U,v,q=pivots[k];A^=U;b^=v;proof^=q
        if not A and b:
            terms=[x for x in range(64) if proof>>x&1]
            checkA=checkb=0
            for x in terms:
                a,v=equations[x];checkA^=a;checkb^=v
            assert (checkA,checkb)==(0,1)
            return 1,terms
    return None

if __name__=="__main__":
    inp=Path(sys.argv[1]).read_text().splitlines()
    assert len(inp)%2==0
    out=[]
    for i in range(0,len(inp),2):
        m,e,mode,odd=map(int,inp[i].split())
        assert mode==-2
        q=list(map(int,inp[i+1].split()))
        assert len(q)==128
        dom=[value_domains(*q[j:j+2]) for j in range(0,128,2)]
        out.append(certificate(dom,odd))
        print(len(out),out[-1])
    if len(sys.argv)>2 and sys.argv[2]=="require-all":assert out and all(x is not None for x in out)
