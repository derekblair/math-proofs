"""Generate safe graph-aware P21 old-unmark input, no cross-color isomorphisms."""
import json, sys
from pathlib import Path
from old21_all_shapes import shapes
ROOT=Path(sys.argv[1])
C=json.loads((ROOT/'local-data.json').read_text())['charts']
S=[(s,c,t,e) for s,c,t,e in shapes(2) if s<=1]
print(len(C),len(S))
for k,a in C.items(): print(k,*a)
for s,c,t,e in S: print(s,c,t,*(v for edge in e for v in edge))
