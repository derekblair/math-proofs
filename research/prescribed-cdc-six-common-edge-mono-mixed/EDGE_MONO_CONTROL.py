#!/usr/bin/env python3
"""Independent physical palette / full six-coordinate lift control."""
from pathlib import Path
from random import Random
import sys

def loads(z):
    p,v=z>>4,z&15
    return tuple(2*(p>>j&1)+(v>>j&1) for j in range(4))+(
        2*(p.bit_count()&1)+(1^v.bit_count()&1),)

def unpack(fields):
    modes=[int(s,16) for s in fields[:4]]
    return tuple(loads(64*w+i) for w,x in enumerate(modes)
                 for i in range(64) if x>>i&1)

def literal_graft(f, x):
    out=set()
    for mono,palette in ((3,(0,2,1,3)), (2,(0,3,1,2))):
        for o in f:
            p=tuple(palette[t] for t in o)
            out.add((*p[:4],mono,p[4]) if x else (*p,mono))
    for row in out:
        s=0
        for t in row:
            s^=t
        assert s==1
    return out

def slices(f,w):
    return {p[:3] for p in f if p[4]==w}

def analytic(g,h):
    return bool(slices(g,3)&slices(h,3) or
        slices(g,1)&{tuple((0,3,2,1)[v] for v in s) for s in slices(h,1)})

def main():
    raw=Path(sys.argv[1]).read_text().splitlines()
    test=Random(672953)
    rows=[unpack(x.split()) for x in raw if 8 <= sum(int(t,16).bit_count() for t in x.split()[:4]) <= 128]
    assert rows
    successes=0
    for j in range(12000):
        a,b=(test.choice(rows) for i in range(2))
        real=bool(literal_graft(a,True)&literal_graft(b,False))
        formula=analytic(a,b)
        assert real==formula,(j,a,b)
        successes+=real
    assert 0<successes<12000
    print(12000,'full six-coordinate physical fixtures; matched:',successes)
if __name__=='__main__':main()
