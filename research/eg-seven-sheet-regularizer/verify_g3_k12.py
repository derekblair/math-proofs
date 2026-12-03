#!/usr/bin/env python3
"""Independent verifier of every impossible first matching edge for one core."""
from itertools import combinations
from pathlib import Path
from sys import argv
import json
from shape_replay import graph

def check(corepath,certpath):
    Q=[tuple(map(int,l.split()))for l in Path(corepath).read_text().splitlines()]
    assert len(Q)==12 and all(4<=a<b<34 and 0<=s<7 for a,b,s in Q)
    assert len({p for a,b,_ in Q for p in (a,b)})==24
    E=graph([1,1,2,2,1,29],[1,1,3],Q)
    degree=[0]*238
    for u,v in E:
        degree[u]+=1;degree[v]+=1
    V=[i for i,d in enumerate(degree) if d==2]
    assert len(V)==42 and all(d in (2,3) for d in degree)
    missing=set(combinations(V,2))-E.keys()
    N=len(missing)
    for line in Path(certpath).read_text().splitlines():
        a,b,C=json.loads(line)
        missing.remove((a,b))
        assert len(C) in (4,8,16,32)
        assert len(C)==len(set(C)) and 0<=min(C)<=max(C)<238
        assert C[0]==a and C[-1]==b
        assert all(tuple(sorted((u,v))) in E for u,v in zip(C,C[1:]))
    assert not missing
    print("verified all",N,"first joins are blocked")
if __name__=='__main__':check(*argv[1:])
