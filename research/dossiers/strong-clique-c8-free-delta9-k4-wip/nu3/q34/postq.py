#!/usr/bin/env python3
"""postq.py — post-classification of level 8 inside e in [16, 21] (cores C5 ++ C6) into the 8-vertex survivor list L8s
(native, Neon review pending). Writes post8 into q34data.json and emits K4D9Q.D.L8s and K4D9Q.P8 (data + check)."""
import json, networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from genq import nxg, c8, findcore, C5, C6, ec
D = json.load(open('q34data.json'))
L8 = D['L']['8']; Ls = []; W = []
for g in L8:
    e = ec(g, 8)
    if e < 16 or e > 21: W.append(['cls', 0, list(range(8))] if False else None); continue
    H = nxg(g, 8)
    assert not c8(H)
    fc = findcore(H, C5 + C6)
    if fc: W.append(['core', fc[0], fc[1]]); continue
    for j, K in enumerate(Ls):
        gm = GraphMatcher(nxg(K, 8), H)
        if gm.is_isomorphic(): W.append(['cls', j, [gm.mapping[a] for a in range(8)]]); break
    else:
        Ls.append(g); W.append(['cls', len(Ls) - 1, list(range(8))])
print('L8s', len(Ls), 'core', sum(1 for w in W if w and w[0] == 'core'))
D['L']['8s'] = Ls; D['W']['p8'] = W
json.dump(D, open('q34data.json', 'w'))
