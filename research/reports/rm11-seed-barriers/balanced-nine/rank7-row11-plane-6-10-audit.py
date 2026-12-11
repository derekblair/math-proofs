from pathlib import Path
from itertools import product
import json,sys
def audit(a,b):
    def dot(x,y):return (x&y).bit_count()&1
    def mul(B,x):
        z=0
        for i,v in enumerate(B):
            if x>>i&1:z^=v
        return z
    def dual(B,y):return sum(dot(v,y)<<i for i,v in enumerate(B))
    def pairs(c):
        return {mul(c['basis'],x):t for x,t in zip(c['short'],c['shortSigns'])}
    def zeros(c):
        return {y for y in range(128) if (lambda z:(c['masks'][z&3]>>((z>>2)^c['shifts'][z&3]))&1)(dual(c['basis'],y))}
    for c in (a,b):assert len({mul(c['basis'],x) for x in range(128)})==128
    assert len(pairs(a))==len(pairs(b))==10 and pairs(a)==pairs(b)
    assert len(zeros(a))==len(zeros(b))==48 and zeros(a)==zeros(b)
    assert all(dot(mul(c['basis'],x),y)==dot(x,dual(c['basis'],y)) for c,x,y in product((a,b),range(128),range(128)))
    print('Both planes: same signed short orbit and 48 frequency zeros; 32,768 exact primal-dual pairings.')
d=Path(__file__).resolve().parent
x,y=map(Path,sys.argv[1:]) if len(sys.argv)==3 else (d/'row11-default.json',d/'row11-plane-6-10.json')
audit(json.loads(x.read_text()),json.loads(y.read_text()))
