import json
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

J=(3,4,5)
T=Q(136,619)
cert=json.loads(Path(__file__).with_name("dual.json").read_text())
assert set(cert)=={''.join(map(str,mode)) for mode in product(range(4),repeat=3)}
dims={e:set() for e in J}
max_seen=0
for mode,c in cert.items():
    assert c[0][0]=="budget"
    R=Q(c[0][1])
    assert 0<=R<=T
    max_seen=max(max_seen,R)
    C=[R*j for j in J]
    total=Q(0)
    for (e,d,s),qw in c[1:]:
        w=Q(qw)
        assert w>0 and e in J
        k=int(mode[J.index(e)])
        if d>0:
            assert k==1 and 1<=s<=d+1 and d<=20
            dims[e].add((d,s))
            L=d*(d+1)//2+s*(d+1); D=s*(d+1)-s*(s-1)//2
            beta=Q(s,2*L)
            v=[1-Q(D,L)+e*beta if j==e else 1-j*beta for j in J]
        else:
            assert k==s and k!=1
            if k==0:
                v=[Q(int(j!=e)) for j in J]
            else:
                fixed=[j for j in J if j!=e][k-2]
                v=[Q(3,2) if j==fixed else Q(0) for j in J]
        for i,a in enumerate(v): C[i]-=w*a
        total+=w
    assert total==1 and min(C)>=0, (mode,total,C)
assert max_seen==T
print("Verified 64 rational dispatcher certificates; exponent",T)
print("Sufficient fixed lattice menu:",{e:sorted(v) for e,v in dims.items()})
