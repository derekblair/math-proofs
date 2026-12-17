#!/usr/bin/env python3
from itertools import product
def choose(states, skip):
    if skip:
        states = {(g, d) for f, d in states for g in range(3) if f != g}
    return {(3-f-c, d+(1 if c==0 else -1))
            for f,d in states for c in (0,1) if f!=c}
def mask(s):
    return sum(1 << (2*f+(d==1)) for f,d in s)
start=frozenset(choose({(0,0),(1,0),(2,0)},False))
pending={start}
seen=set()
while pending:
    s=pending.pop()
    if s in seen: continue
    seen.add(s)
    assert {(2,-1),(2,1)} <= s
    for a,b in product((False,True),repeat=2):
        pending.add(frozenset((f,d) for f,d in choose(choose(s,a),b) if abs(d)==1))
assert {mask(s) for s in seen} == {54,57,63}
print("arbitrary odd gap schedule masks", sorted(mask(s) for s in seen), "start", mask(start))
