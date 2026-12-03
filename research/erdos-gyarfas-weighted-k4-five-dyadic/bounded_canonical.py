#!/usr/bin/env python3
"""Group bounded cover catalogue outputs by cyclic presentation equivalence."""
from collections import Counter
from pathlib import Path
import json,sys
from min_seven_orbits import canonical
a=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    words=line.split();assert words[0]=="negative" and len(words)==11
    v=[int(z)for z in words[1:]]
    t,w,g=v[0],tuple(v[1:7]),tuple(v[7:])
    assert sum(w)==t
    a.add(canonical(w,g))
print(len(a),"classes",sorted(Counter(sum(w)for w,g in a).items()))
if len(sys.argv)>2:
    Path(sys.argv[2]).write_text("".join(json.dumps([w,g])+"\n"for w,g in sorted(a,key=lambda p:(sum(p[0]),p))))
