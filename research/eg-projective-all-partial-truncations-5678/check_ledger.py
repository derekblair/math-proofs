#!/usr/bin/env python3
"""No surviving actual-facet diamond has its two degree-two leaves O1."""
from pathlib import Path
import sys
found=0
for line in Path(sys.argv[1]).read_text().splitlines():
    if ':' not in line: continue
    k,c=line.split(':')
    ridge,center,leaf1,degree3,leaf3,*rest=map(int,k.split())
    assert center==2
    assert (leaf1,leaf3)!=(1,1)
    found+=int(c)
assert found==3841
print("Facial diamonds cannot have both degree-two leaves O1")
