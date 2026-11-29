"""Exact geometric and local-field screening of a 12/15 support."""
from itertools import combinations
import json,sys

def lift(v,p):return v|(((v.bit_count()&1)^p)<<7)
def nb(x):return [x^(1<<k) for k in range(8)]
def solve(a,b):
    L={lift(v,0) for v in a}
    R={lift(v,1) for v in b}
    H=L|R
    assert len(H)==27 and H.isdisjoint(y for x in H for y in nb(x))
    q=[sum(y in H for y in nb(x)) for x in range(256)]
    C=[sum(q[x]//2 for x in range(256) if x.bit_count()%2==i) for i in range(2)]
    assert C==[16,4],C
    tl={x:(0 if x in L else 2+q[x]%2) for x in range(256) if x.bit_count()%2==0}
    # Necessary signed local relation when opposite fields are uniformly 2/3.
    def eligible(x,t):
        # a+b=t; 2a+3b=8. Holes are handled separately by t=0,RHS=0.
        a=3*t-8
        b=8-2*t
        av=[sum(tl[y]==i for y in nb(x)) for i in (2,3)]
        return all(abs(u)<=v and (u-v)%2==0 for u,v in zip((a,b),av))
    # Test all possible three field-4 locations.
    O={x for x in range(256) if x.bit_count()%2==1 and x not in R}
    some_forced={x for x in O if not eligible(x,2+q[x]%2)}
    choices={x for x in O if q[x]%2==0 and eligible(x,4)}
    print('holes',sorted(L),sorted(R))
    print('pressures left,right',C,'required anomalies',sorted(some_forced),'eligible field4',sorted(choices))
    if not some_forced<=choices:return False
    remaining=[]
    for v in combinations(sorted(choices),3):
        F=set(v)
        if some_forced-F:continue
        if any(q[x]>=4 and q[x]%2==0 and tl[x]==2 and len(F.intersection(nb(x))) < q[x]//2-1 for x in tl):continue
        remaining.append(v)
    print('anomaly location candidates',len(remaining))
    return bool(remaining)
if __name__=='__main__':
    s=open(sys.argv[1]).read().splitlines()[-1].split()
    a=list(map(int,s[s.index('left')+1:s.index('right')]))
    b=list(map(int,s[s.index('right')+1:]))
    print('passes necessary sign-independent tests:',solve(a,b))
