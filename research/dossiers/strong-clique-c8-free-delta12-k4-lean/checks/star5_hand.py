#!/usr/bin/env python3
"""Cross-check of the HAND proof of Lemma 4.1 (PROOF_K4D12.md section 4A). Native, Neon review pending.
Checks: (1) the C4-free graphs on 5 labelled vertices with >= 4 edges fall into exactly the 10 iso classes
listed in the proof (K14, P5, chair, paw+K1, K3+K2, C5, bull, cricket, tadpole, butterfly), none with >= 7 edges;
(2) each listed non-star class has the listed Hamilton cycle with exactly 3 F-edges; (3) K14 has no C4 and no
Hamilton cycle with exactly 3 F-edges (every Hamilton cycle meets the centre in exactly 2 F-edges)."""
import itertools
V = range(5); P = list(itertools.combinations(V, 2)); PERMS = list(itertools.permutations(V))
n = lambda E: frozenset(tuple(sorted(e)) for e in E)
canon = lambda E: min(tuple(sorted(tuple(sorted((p[x], p[y]))) for x, y in E)) for p in PERMS)
def c4(E):
    return any(all(tuple(sorted((q[i], q[(i+1) % 4]))) in E for i in range(4)) for q in itertools.permutations(V, 4))
def ham3(E, cyc):
    return len(set(cyc)) == 5 and sum(tuple(sorted((cyc[i], cyc[(i+1) % 5]))) in E for i in range(5)) == 3
CL = {  # name: (edges, Hamilton cycle with exactly 3 F-edges)  [a..e = 0..4]
 "P5": ([(0,1),(1,2),(2,3),(3,4)], [0,1,2,4,3]),
 "chair": ([(0,1),(0,2),(0,3),(3,4)], [1,0,3,4,2]),
 "paw+K1": ([(0,1),(1,2),(0,2),(2,3)], [0,1,2,3,4]),
 "K3+K2": ([(0,1),(1,2),(0,2),(3,4)], [0,1,2,3,4]),
 "C5": ([(0,1),(1,2),(2,3),(3,4),(0,4)], [0,1,2,4,3]),
 "bull": ([(0,1),(1,2),(0,2),(0,3),(1,4)], [3,0,1,2,4]),
 "cricket": ([(0,1),(1,2),(0,2),(2,3),(2,4)], [0,1,2,3,4]),
 "tadpole": ([(0,1),(1,2),(0,2),(2,3),(3,4)], [0,1,2,4,3]),
 "butterfly": ([(0,1),(0,2),(1,2),(2,3),(2,4),(3,4)], [0,2,1,3,4]),
}
STAR = [(0,1),(0,2),(0,3),(0,4)]
want = {canon(E): nm for nm, (E, _) in CL.items()}; want[canon(STAR)] = "K14"
found = set()
for m in range(4, 11):
    for E in itertools.combinations(P, m):
        if c4(n(E)): continue
        assert m <= 6, E
        c = canon(E); assert c in want, ("unlisted", E); found.add(c)
assert found == set(want), "listed class not realised"
for nm, (E, cyc) in CL.items():
    assert not c4(n(E)) and ham3(n(E), cyc), nm
S = n(STAR); assert not c4(S)
assert not any(ham3(S, [0, *q]) for q in itertools.permutations(range(1, 5)))
print("OK star5_hand: 10 classes, 9 witnesses, star exceptional")
