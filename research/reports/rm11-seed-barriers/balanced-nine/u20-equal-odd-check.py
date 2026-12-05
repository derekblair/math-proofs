from runpy import run_path
from functools import reduce
from operator import xor
from collections import Counter
a=run_path('high-support-bounds.py')
small,rank,H,Q,mask=[a[k] for k in ('small','rank','H','Q','mask')]
def flip(v,r):return mask(lambda y:v>>(y^r)&1)
checked=Counter(); jets=Counter()
for d,A,x,sgn,E in small(6):
    s=E.bit_count()
    if s==12 and d==4:
        assert not any(E&~B==0 for B in Q)
        checked['rank4 12 not contained in balanced rank2']+=1
    if s==21:
        assert min((E^flip(E,r)).bit_count() for r in range(1,32))==10
        checked['support21 derivative min10']+=1
    if s!=24:continue
    assert all((E^flip(E,r)).bit_count() in (0,8,16) for r in range(1,32))
    for r in range(1,32):
        if flip(E,r)!=E:continue
        step=1<<(r.bit_length()-1)
        root=[b for b in range(32) if not b&step]
        holes=[y for y in root if not E>>y&1]
        assert len(holes)==4
        if d==3:
            assert reduce(xor,holes)==0
            checked['rank3 24 complement plane']+=1
        elif d==4:
            assert r==16 and root==list(range(16))
            Du=H([int(y in A+list(x)) for y in range(32)])
            for v in root:
                J=holes+[v]
                if v in holes or rank([y^J[0] for y in J[1:]])!=4:continue
                jc=reduce(xor,J)
                values=tuple(sorted(abs(Du[y^jc]) for y in J))
                assert max(values)>2
                jets[values]+=1
        else:raise AssertionError(d)
print('exact normalized checks',dict(checked))
print('rank4 E24 with affine basis J: unsigned magnitude profile',dict(jets))
