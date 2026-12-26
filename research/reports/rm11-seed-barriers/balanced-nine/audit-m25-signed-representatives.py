"""Independently classify each supplied row by all ordered affine bases."""
from itertools import permutations
from pathlib import Path
from collections import defaultdict
import sys

seen=defaultdict(set)
for line in Path(sys.argv[1]).read_text().splitlines():
    r,i,W,claimed,_key,*t=line.split()
    r,i,W,claimed=map(int,(r,i,W,claimed))
    pts=[tuple(map(int,x.split(':'))) for x in t]
    assert len(pts)==8
    if r==7:
        assert pts==[(0,1)]+[(1<<j,1) for j in range(7)] and claimed==1
        print(r,i,claimed)
        continue
    reps=set()
    for B in permutations(range(8),r+1):
        x0,v0=pts[B[0]]
        vec={0:(0,1)}
        for j,b in enumerate(B[1:]):
            y,v=pts[b]
            z=y^x0
            if z in vec:break
            vec.update({x^z:(new|(1<<j),w*v*v0) for x,(new,w) in vec.items()})
        else:
            others=[]
            for b,(x,v) in enumerate(pts):
                if b not in B:
                    y,w=vec[x^x0]
                    others.append((y,v*w*v0))
            reps.add(tuple(sorted(others)))
    assert len(reps)==claimed,(r,i,len(reps),claimed)
    assert seen[r].isdisjoint(reps),(r,i)
    seen[r].update(reps)
    print(r,i,len(reps))
assert len(seen[5])==1300 and len(seen[6])==114
print("independent basis-replay census covers all 1415 normalized rows")
