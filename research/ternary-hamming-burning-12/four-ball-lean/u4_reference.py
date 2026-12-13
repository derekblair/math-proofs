#!/usr/bin/env python3
"""Independent reference for the four-ball counts used by the Lean certificates.

U4(profile) = number of ternary words whose agreement counters with four normalized
centres stay inside the box `agreement_i <= n - L + i`. It is computed by a plain
dictionary dynamic program over the columns of the profile. This shares no code with
the packed Lean evaluator (`FourBall.evalSix`).

Usage: u4_reference.py n L m12,m13,m23,m14,m24,m34 [...]
  u4_reference.py 20 14 0,0,0,7,7,6   ->  316901060  (Lean: evalSix 32 (caps 20 14) ...)
"""
import sys
from collections import defaultdict
BUMPS = {  # finest column type -> bump vectors of the three symbols
 'p12': [(1,1,0,0),(0,0,1,0),(0,0,0,1)], 'p13': [(1,0,1,0),(0,1,0,0),(0,0,0,1)],
 'p23': [(1,0,0,0),(0,1,1,0),(0,0,0,1)], 'p14': [(1,0,0,1),(0,1,0,0),(0,0,1,0)],
 'p24': [(1,0,0,0),(0,1,0,1),(0,0,1,0)], 'p34': [(1,0,0,0),(0,1,0,0),(0,0,1,1)]}
def u4(caps, prof):
    st = {(0,0,0,0): 1}
    for name, m in zip(['p12','p13','p23','p14','p24','p34'], prof):
        for _ in range(m):
            nx = defaultdict(int)
            for v, k in st.items():
                for b in BUMPS[name]:
                    w = tuple(x+y for x, y in zip(v, b))
                    if all(x <= c for x, c in zip(w, caps)): nx[w] += k
            st = nx
    return sum(st.values())
n, L = int(sys.argv[1]), int(sys.argv[2])
caps = [n - L + i for i in range(4)]
for arg in sys.argv[3:]:
    prof = tuple(int(x) for x in arg.split(','))
    print(arg, u4(caps, prof))
