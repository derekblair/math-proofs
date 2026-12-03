#!/usr/bin/env python3
"""Verify literal isolation cuts for candidate gain-three 12-orbit cores."""
from collections import Counter
from pathlib import Path
from sys import argv
from shape_replay import graph
import json

def check(f):
    seen=set()
    for line in f:
        raw,a,blockers=json.loads(line)
        Q=tuple(sorted(map(tuple,raw)))
        assert len(Q)==12
        assert len({p for u,v,q in Q for p in (u,v)})==24
        assert all(4<=u<v<34 and 0<=q<7 for u,v,q in Q)
        assert Q not in seen
        seen.add(Q)
        E=graph([1,1,2,2,1,29],[1,1,3],Q)
        D=Counter(u for e in E for u in e)
        V={u for u in range(238) if D[u]==2}
        assert len(V)==42 and a in V
        missing={b for b in V if b!=a and tuple(sorted((a,b))) not in E}
        for b,C in blockers:
            missing.remove(b)
            assert len(C) in (4,8,16,32) and len(C)==len(set(C))
            assert C[0]==a and C[-1]==b
            assert all(tuple(sorted(e)) in E for e in zip(C,C[1:]))
        assert not missing
    print("checked actual first-partner obstruction on",len(seen),"cores")
if __name__=='__main__':
    with open(argv[1]) as f:check(f)
