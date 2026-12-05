#!/usr/bin/env python3
"""mkvec3.py tag: write vectors_<tag>.json for emitB13.py: every survivor class x F rep x box vector (native, Neon review pending)."""
import sys, json
from surv3 import D, REPS3, rows2cq, box
tag = sys.argv[1]; V = []
for j, g in enumerate(D['L'][tag]):
    cq = rows2cq(g); E = len(cq)
    for gi, F in enumerate(REPS3):
        for m in box(F, 40 + len(F) - E):
            V.append({'Q': 'L%s_%d' % (tag, j), 'gi': gi, 'key': '%s/%d/F%d/%s' % (tag, j, gi, m), 'q': len(g), 'cq': cq, 'F': F, 'm': m})
json.dump(V, open('vectors_%s.json' % tag, 'w')); print(tag, len(V))
