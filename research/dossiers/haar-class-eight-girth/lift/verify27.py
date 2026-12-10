#!/usr/bin/env python3
"""Check the fixed depth-27 collision roster and the eight literal 54-cycles."""
import hashlib, sys
from collections import Counter
import lift
import witness8 as dense

path=sys.argv[1] if len(sys.argv)>1 else "packed27.txt"
with open(path,"rb") as f:
    assert hashlib.sha256(f.read()).hexdigest()=="7e6d2b90d9bd98d6f69ef963acfa58668792615525a30a0c942c9be80c3116b3"
g,p,f,b=lift.main(27,path)
assert g==p==2985 and not f
assert len(b)==20 and sum(b.values())==2985
S={int(s.split()[0]) for s in open("w64param.txt")}
short={int(r):w for r,w in map(str.split,open("w54param.txt"))}
assert len(S)==24 and len(short)==8 and set(short)==(set(b)&S)
for r,w in short.items():
    a=dense.gen((1,)*8)
    c=dense.gen(dense.WEIGHTS[:7]+(r,))
    k=(dense.I,a,c)
    dense.gp=(k,tuple(map(dense.inv,k)))
    assert len(w)==54
    dense.verify_cycle(w)
print("exact girth 54:",sorted(short))
print("girth >=56:",sorted(S-set(short)))
