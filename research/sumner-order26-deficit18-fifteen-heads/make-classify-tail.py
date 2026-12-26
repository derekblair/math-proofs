#!/usr/bin/env python3
"""Regenerate full H8 classifier from exact published classify-six-heads.py; no inputs altered."""
from pathlib import Path
import sys,re
names={
    "16[1,1,13]":"r13-q-two-out",
    "16[15[1,13]]":"r13-q-unary",
    "16[1,14[1]]":"r14-x-q-out",
    "16[14[1]]":"r14-x-q-in",
    "16[15[14[1]]]":"r14-x-chain",
    "16[15[13]]":"r13-inner-in",
    "16[14[13]]":"r13-outer-in",
    "16[1,14[13]]":"r13-outer-out",
    "16[2[1],13]":"r13-b2+",
    "16[2,13]":"r13-b2-",
    "16[1,1,1]":"q-three-single",
    "16[1,2[1]]":"q-b2-leaf",
    "16[3[1,1]]":"q-b3-star",
    "16[3[2[1]]]":"q-b3-path",
    "16[15[1,1]]":"r-two-single",
    "16[15[2[1]]]":"r-b2+",
    "16[15[2]]":"r-b2-",
}
old=('fork','b2+','b2-','terminal-outleaf','r14-leaf-in','r14-leaf-out')
assert len(sys.argv) in (2,3)
src=Path(sys.argv[1]).read_text()
allnames=list(names)
if len(sys.argv)==3:
    # Optional sealed tranche stop: 2 for R13; 10 adds the next 8; 17 closes Safe.
    nn=int(sys.argv[2]); assert nn in (2,10,17)
    names={x:names[x] for x in allnames[:nn]}
needle="   if head2:\n"
assert src.count(needle)==1
src=src.replace(needle,'''   def sig(B):
    return str(B[0])+("["+",".join(sig(c) for c in B[-1])+"]" if B[-1] else "")
   extraHead='''+repr(names)+'''.get(sig(N))
   if extraHead:
    assert head2 is None
    head2=extraHead
'''+needle)
S=re.compile(r"(gainHeads=\{q:sum\(a\['fork2'\] for a in out if a\['head2'\]==q\) for q in )\([^)]*\)")
src,n=S.subn(lambda m:m.group(1)+repr(old+tuple(names.values())),src);assert n==1
print(src,end='')
