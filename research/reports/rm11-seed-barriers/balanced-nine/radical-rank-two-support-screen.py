"""Test if any of the three active cosets can have k <= 4 low terms."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import runpy

mod=runpy.run_path(str(Path(__file__).resolve().parent/'radical-rank-two-final.py'))
F=(1<<64)-1
def pc(t):return t.bit_count()&1
H=[sum(pc(a&z)<<z for z in range(64)) for a in range(64)]
bank={0:{0},2:{H[a] for a in range(1,64)},3:{H[a]|H[b] for a,b in combinations(range(1,64),2)},4:set()}
for a,b,c in combinations(range(1,64),3):
    for u,v,w in ((a,b,c),(b,a,c),(c,a,b)):
        # The two positive characters are (0,u), the negatives (v,w).
        P,Hv,Hw=H[u],H[v],H[w]
        Z=(~(P|Hv|Hw))|(P&(Hv^Hw))
        bank[4].add(F&~Z)
assert all(not (B&1) for bs in bank.values() for B in bs)
# Cross-check each 4-term bank mask's population against the possible ranks.
assert {s.bit_count() for s in bank[4]}=={16,40}
print('bank',[(k,len(bs)) for k,bs in bank.items()],flush=True)

B={k:sorted(bs) for k,bs in bank.items()}
def index(bs):
    rows=[bytearray((len(bs)+7)//8) for _ in range(64)]
    for i,v in enumerate(bs):
        while v:
            t=v&-v
            rows[t.bit_length()-1][i//8]|=1<<(i%8)
            v^=t
    return [int.from_bytes(r,'little') for r in rows]
I={k:index(bs) for k,bs in B.items()}
from functools import lru_cache
@lru_cache(maxsize=100000)
def allowed(z0,z1):
    ans={}
    for k,bs in B.items():
        z=z0|z1
        cand=(1<<len(bs))-1
        while z and cand:
            j=z&-z
            m=I[k][j.bit_length()-1]
            cand&=m if j&z1 else ~m
            z^=j
        acc=[]
        while cand:
            t=cand&-cand
            acc.append(bs[t.bit_length()-1])
            cand^=t
        ans[k]=acc
    return ans
def positions(h,P):
    a,b,c,d=P
    basis=[a^b,a^c]
    span={0,*basis,a^d}
    for i in range(8):
        t=1<<i
        if t not in span:
            basis.append(t)
            span|={z^t for z in span}
    assert len(span)==256 and len(basis)==8
    W=[0]*5
    for q in range(64):
        x=a
        for i,t in enumerate(basis[2:]):
            if q>>i&1:x^=t
        w=0 if q==0 else sum(h[x^t]==0 for t in (0,a^b,a^c,a^d))
        W[w]|=1<<q
    return W

def passes(W,ks):
    # Look for a jointly compatible support tuple when three low spectra are
    # known, or consistency of any constrained pair otherwise.
    z0,z1,z2,z3,z4=W
    A=allowed(z0,z1)
    if A[0]:return True,tuple(k for k in A if A[k])
    for a,b,c in ks:
        if not A[a] or not A[b]:continue
        if c<=4 and not A[c]:continue
        for P in A[a]:
            for Q in A[b]:
                if z3&~(P|Q):continue
                if c>4:return True,tuple(k for k in A if A[k])
                for R in A[c]:
                    at_least_two=(P&Q)|(P&R)|(Q&R)
                    at_least_one=P|Q|R
                    three=P&Q&R
                    if (z2&(~at_least_one|three) or z3&~at_least_two
                        or z4&(at_least_two^three)):continue
                    return True,tuple(k for k in A if A[k])
    return False,tuple(k for k in A if A[k])

ks=[(a,b,c) for a in range(2,5) for b in range(a,5) for c in range(b,13)
    if a%2==b%2==c%2 and a+b+c<=12]
assert ks==[(2,2,2),(2,2,4),(2,2,6),(2,2,8),(2,4,4),(2,4,6),(3,3,3),(3,3,5),(4,4,4)]

if __name__=='__main__':
    for i,rows in enumerate(mod['ROWS']):
        h,G=mod['spectra'](rows)
        Z={z for z,v in enumerate(h) if v==0}
        o=[((a,b,c,a^b^c),1) for a,b,c in combinations(sorted(Z),3) if a^b^c>c and a^b^c in Z]
        tally=Counter()
        for p,n in o:
            W=positions(h,p)
            feasible,wins=passes(W,ks)
            tally[feasible,wins]+=n
        counts=tuple(sum(n for (passed,_),n in tally.items() if passed==p) for p in (False,True))
        assert counts==[(27624,5322),(29760,3090)][i],counts
        print(i,len(o),counts,flush=True)
