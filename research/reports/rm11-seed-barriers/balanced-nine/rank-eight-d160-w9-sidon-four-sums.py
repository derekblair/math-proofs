#!/usr/bin/env python3
"""Counts of unpaired directions that can collapse a four-subset."""
from collections import Counter

two=[x for x in range(1<<9) if x.bit_count()==2]
four=[x for x in range(1<<9) if x.bit_count()==4]
for R,expected in [(0,{1:126}), (63,{1:51,2:30}), (255,{1:56,2:35})]:
    rep=lambda v:min(v,v^R)
    pairs={rep(x) for x in two}
    assert len(pairs)==36 and 0 not in pairs
    M=Counter(rep(x) for x in four if rep(x) not in pairs and rep(x))
    H=Counter(M.values())
    assert dict(H)==expected
    print("rank",8-bool(R),"relation weight",R.bit_count(),
          "four-sum directions",len(M),"multiplicities",sorted(H.items()))
