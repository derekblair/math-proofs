"""Check a deterministic sample of emitted budget-18 pins directly."""
from pathlib import Path
import sys

def chi(x,y):return 1-2*((x&y).bit_count()%2)
def wht(v):
    return [sum(w*chi(x,y) for x,w in enumerate(v)) for y in range(128)]
def audit(root,bank):
    raw=root.read_text().split()
    F=list(map(int,raw[1:65]))*2
    A=list(map(int,raw[65:]))+[0]*64
    assert wht(F)==A
    wt=sum(f!=0 for f in F)
    data=bank.read_text().splitlines()
    inds={i*(len(data)-1)//31 for i in range(32)} if data else set()
    cases=0;pal={6,-2,-10,-18}
    for i in sorted(inds):
        tag,k,z,h,*v=data[i].split();k,z,h=map(int,(k,z,h))
        assert tag=='pin' and 1<=z<128 and h in (0,1)
        S=dict(tuple(map(int,t.split(':'))) for t in v)
        assert len(S)==len(v)==k
        assert all(0<=x<128 and s in (-1,1) and F[x] in (s,0) for x,s in S.items())
        out=sum(not F[x] for x in S);assert k==10 and out<=4
        T=[sum(s*chi(x,y) for x,s in S.items()) for y in range(128)]
        rows=[a-3*t for a,t in zip(A,T)]
        assert all(w in pal or -w in pal for w in rows)
        phase=[1 if w in pal else -1 for w in rows]
        W=wht(phase)
        assert all((not W[x]) if chi(x,z)!=1-2*h else abs(W[x])==16 for x in range(128))
        assert all(not W[x] or W[x]==16*s for x,s in S.items())
        up=sum(not F[x] and not W[x] for x in range(128))-sum(bool(F[x]) and not W[x] for x in S)
        assert (109-wt)%3==0 and up>=2*k-2*((109-wt)//3)+4*out
        cases+=1
    print('bank rows',len(data),'direct signed controls',cases)
if __name__=='__main__':audit(*map(Path,sys.argv[1:]))
