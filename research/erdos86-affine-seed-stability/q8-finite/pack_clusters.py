#!/usr/bin/env python3
"""Partition the 180 literal catalogue facets; the scanner recomputes cores."""
from pack_facets import catalogue_rows
from pathlib import Path
import json,sys
source=json.loads(Path('orbit-masks.json').read_text())
rows=list(catalogue_rows(source))
threshold=int(sys.argv[1]) if len(sys.argv)>1 else 288
groups=[]
for i,s in enumerate(source):
    a=int(s,16)
    matches=[((a&common).bit_count(),k) for k,(common,_) in enumerate(groups)]
    if matches and max(matches)[0]>=threshold:
        _,k=max(matches)
        common,g=groups[k]
        groups[k]=(a&common,g+[i])
    else:
        groups.append((a,[i]))
for _,g in groups:assert g
assert sorted(i for _,g in groups for i in g)==list(range(180))
print(len(groups))
for _,g in groups:
    print(len(g))
    for i in g:
        print(i,*rows[i][-1])
