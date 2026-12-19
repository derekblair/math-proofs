"""Recompute all remaining palette orbits from the exact marked census."""
import ast
import json
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
source=Path(sys.argv[1]) if len(sys.argv)>1 else here.parent/"census/RESIDUAL.log"
G=[((1,0),(0,1)),((0,1),(1,0)),((-1,0),(-1,1)),
   ((-1,1),(-1,0)),((0,-1),(1,-1)),((1,-1),(0,-1))]
def palettes(h,a,b,d):
    def rel(x,y):
        return y%d==0 and (x-b*(y//d))%a==0
    for (u,v),(s,t) in G:
        new_a=next(i for i in range(1,h+1) if rel(i*u,i*v))
        assert h%new_a==0
        new_d=h//new_a
        z=[i for i in range(new_a) if rel(i*u+new_d*s,i*v+new_d*t)]
        assert len(z)==1
        yield new_a,z[0],new_d
R=[]
for line in source.read_text().splitlines():
    if not line or not line[0].isdigit(): continue
    h=int(line.split()[0])
    for a,b,d in ast.literal_eval(line[line.index("["):]):
        assert a*d==h
        p=min(palettes(h,a,b,d))
        R.append((h,*p))
assert len(R)==112
U=set(R); assert len(U)==33
weak=Path(sys.argv[2]) if len(sys.argv)>2 else here.parent/"weak-theta"
assert {tuple(row) for row in json.loads((weak/"CANONICAL.json").read_text())}==U
small=set(t for t in U if t[0]<=18)
c={tuple((a*d,a,b,d)) for (a,b,d),_,_ in json.loads((here/"HANDCUFF.json").read_text())}
t={tuple(z) for z,_ in json.loads((here/"THETA.json").read_text())}
assert not c&t
assert len(c)==11 and len(t)==3
assert U-small==c|t
assert len(small)==19
handled={tuple((a*d,a,b,d)) for (a,b,d),_,_ in json.loads((weak/"HANDCUFF-SMALL.json").read_text())}
assert len(handled)==7 and handled<=small
left=small-handled
assert len(left)==12 and max(t[0] for t in left)==9
weak_theta={tuple(q) for q,_ in json.loads((weak/"THETA-ALL-MOD.json").read_text())}
assert U-weak_theta=={(2,1,0,2),(4,2,0,2),(4,2,1,2),(5,5,1,1),(6,2,0,3),(7,7,2,1)}
print("112 input kernels, 33 palette orbits; 14 additional true cases; 19 remaining.")
for item in sorted(small):print(*item)
print("Combined unconditional residual:",len(left),"orbits, maximum order",9)
print("Possible minimum-counterexample residual:",len(U-weak_theta),"orbits")
