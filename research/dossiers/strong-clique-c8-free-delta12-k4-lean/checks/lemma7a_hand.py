#!/usr/bin/env python3
"""Cross-check of the HAND proof of Lemma 7A (PROOF_K4D12.md, section 3A). Native, Neon review pending.
Checks, exhaustively:
 (1) HC5: K5 minus <=1 edge is Hamilton-connected.
 (2) HC6+: K6 minus a set M' of <=3 edges has a Hamilton a-b path unless M' is a triangle inside
     R'=V-{a,b} or a 3-star at r in R' with its 3 leaves = R'-{r}.  (and these exceptions really fail)
 (3) iso classes of graphs with <=5 edges on 7 vertices: 40 = 1+1+2+5+10+21; labeled total 27896.
 (4) every labeled (M, {a,b}) with |M|<=5 is covered by Shortcut A or is isomorphic to a listed
     residual case R1..R7 (explicit path verified after transport) or to the pendant exception E.
 (5) every labeled (M, 4-set S) with |M|<=5, Delta(M)<=4 is covered by Shortcut B or C or is
     isomorphic to a listed residual case A1..A4 (explicit path verified after transport).
"""
import itertools
from math import comb
V7 = range(7)
def ok_path(Ms, s):
    return all((min(s[i], s[i+1]), max(s[i], s[i+1])) not in Ms for i in range(len(s)-1))
def ham_exists(Ms, verts, a, b):
    R = [v for v in verts if v not in (a, b)]
    return any(ok_path(Ms, [a, *q, b]) for q in itertools.permutations(R))
def norm(E): return frozenset((min(x, y), max(x, y)) for x, y in E)
# (1)
P5 = list(itertools.combinations(range(5), 2))
for m in range(2):
    for E in itertools.combinations(P5, m):
        for a, b in itertools.permutations(range(5), 2):
            assert ham_exists(set(E), range(5), a, b)
print("HC5 ok")
# (2)
def hc6_exception(Ms, verts, a, b):
    R = [v for v in verts if v not in (a, b)]
    Ms = [e for e in Ms if e[0] in verts and e[1] in verts]
    if len(Ms) != 3 or not all(x in R and y in R for x, y in Ms): return False
    deg = {r: sum(r in e for e in Ms) for r in R}
    tri = sorted(deg.values()) == [0, 2, 2, 2]
    star = sorted(deg.values()) == [1, 1, 1, 3]
    return tri or star
def hc6plus_applies(Ms, verts, a, b):
    Mloc = [e for e in Ms if e[0] in verts and e[1] in verts]
    return len(Mloc) <= 3 and not hc6_exception(Mloc, verts, a, b)
P6 = list(itertools.combinations(range(6), 2))
for m in range(4):
    for E in itertools.combinations(P6, m):
        for a, b in itertools.permutations(range(6), 2):
            h = ham_exists(set(E), range(6), a, b)
            assert h == (not hc6_exception(list(E), range(6), a, b)), (E, a, b)
print("HC6+ ok (exact characterisation)")
# (3)
P7 = list(itertools.combinations(V7, 2))
PERMS = list(itertools.permutations(V7))
def canon(E):
    return min(tuple(sorted((min(p[x], p[y]), max(p[x], p[y])) for x, y in E)) for p in PERMS)
classes = {}
labeled = 0
for m in range(6):
    for E in itertools.combinations(P7, m):
        labeled += 1
assert labeled == 27896 == sum(comb(21, m) for m in range(6))
# canonical forms via a cheaper invariant-bucket + exact canon only on reps
import collections
seen = set(); reps = []
for m in range(6):
    for E in itertools.combinations(P7, m):
        c = canon(E) if m <= 3 else None
        if c is None:
            # exact canon for m in {4,5} is fine too (27896*5040 too slow), so bucket by degree seq first
            pass
        else:
            if c not in seen: seen.add(c); reps.append(c)
# for m = 4, 5 enumerate canonical forms by extending reps of size m-1 (every graph is an extension)
for m in (4, 5):
    newreps = set()
    for R in [r for r in reps if len(r) == m-1]:
        for e in P7:
            if e in R: continue
            newreps.add(canon(R + (e,)))
    for c in sorted(newreps): reps.append(c)
cnt = collections.Counter(len(r) for r in reps)
print("iso classes:", len(reps), dict(cnt))
assert len(reps) == 40 and [cnt[m] for m in range(6)] == [1, 1, 2, 5, 10, 21]
# residual tables (as written in PROOF_K4D12.md section 3A)
RES_P6 = {  # name: (M edges, (a,b), path)
 "R1": ([(0,1),(0,2),(0,3),(0,4),(0,5)], (0,1), [0,6,2,3,4,1]),
 "R2": ([(0,1),(0,2),(0,3),(0,4),(1,5)], (0,1), [0,5,2,3,4,1]),
 "R3": ([(0,1),(0,2),(0,3),(0,4),(5,6)], (0,1), [0,5,2,3,4,1]),
 "R4": ([(0,1),(0,2),(0,3),(0,4),(5,6)], (0,5), [0,6,1,2,3,5]),
 "R5": ([(0,1),(0,2),(0,3),(1,4),(1,5)], (0,1), [0,4,2,3,6,1]),
 "R6": ([(0,1),(0,2),(0,3),(1,4),(5,6)], (0,1), [0,4,2,3,5,1]),
 "R7": ([(0,1),(0,2),(0,3),(4,5),(4,6)], (0,4), [0,5,1,2,3,4]),
}
EXC = ([(0,1),(0,2),(0,3),(0,4),(0,5)], (0,6))
RES_AH = {
 "A1": ([(0,1),(0,2),(0,3),(0,4),(5,6)], (1,2,3,4), [1,3,4,5,0,6,2]),
 "A2": ([(0,1),(0,2),(1,2),(3,4),(5,6)], (3,4,5,6), [3,0,5,1,6,2,4]),
 "A3": ([(0,1),(0,2),(1,3),(2,4),(5,6)], (3,4,5,6), [3,0,5,1,2,6,4]),
 "A4": ([(0,1),(0,2),(1,3),(4,5),(4,6)], (2,3,5,6), [2,1,4,0,5,6,3]),
}
for nm, (E, (a, b), s) in RES_P6.items():
    assert len(s) == 6 and len(set(s)) == 6 and s[0] == a and s[-1] == b and ok_path(norm(E), s), nm
for nm, (E, S, s) in RES_AH.items():
    assert len(s) == 7 and len(set(s)) == 7 and s[0] in S and s[-1] in S and ok_path(norm(E), s), nm
print("residual witnesses ok")
def shortcutA(Ms, a, b):
    return any(hc6plus_applies(Ms, [v for v in V7 if v != o], a, b) for o in V7 if o not in (a, b))
def shortcutB(Ms, S):
    for x in S:
        verts = [v for v in V7 if v != x]
        N = [t for t in V7 if t != x and (min(x, t), max(x, t)) not in Ms]
        for s in S:
            if s == x: continue
            for t in N:
                if t != s and hc6plus_applies(Ms, verts, s, t): return True
    return False
def shortcutC(Ms, S):
    for x in V7:
        if x in S: continue
        N = [t for t in V7 if t != x and (min(x, t), max(x, t)) not in Ms]
        for s in S:
            if s not in N: continue
            verts = [v for v in V7 if v not in (x, s)]
            if sum(1 for e in Ms if e[0] in verts and e[1] in verts) > 1: continue
            for q in N:
                if q == s: continue
                if any(s2 != s and s2 != q for s2 in S): return True
    return False
def iso_to(Ms, key, target):
    """find perm p with p(M)=target M and p(key)=target key (key: tuple pair-as-set or set)"""
    tE, tk = target
    tE = norm(tE)
    for p in PERMS:
        if norm((p[x], p[y]) for x, y in Ms) == tE and frozenset(p[k] for k in key) == frozenset(tk):
            return p
    return None
nA = nR = nE = 0; nB = nC = nAres = 0; nAH = 0
resP_used = collections.Counter(); resA_used = collections.Counter()
for m in range(6):
    for E in itertools.combinations(P7, m):
        Ms = set(E)
        deg = collections.Counter(v for e in E for v in e)
        for a, b in itertools.combinations(V7, 2):
            if shortcutA(Ms, a, b): nA += 1; continue
            hit = None
            for nm, (TE, tk, s) in RES_P6.items():
                if len(TE) != m: continue
                p = iso_to(E, (a, b), (TE, tk))
                if p is not None:
                    inv = {p[v]: v for v in V7}
                    s2 = [inv[v] for v in s]
                    assert set((s2[0], s2[-1])) == {a, b} and ok_path(Ms, s2) and len(set(s2)) == 6
                    hit = nm; break
            if hit: nR += 1; resP_used[hit] += 1; continue
            p = iso_to(E, (a, b), EXC) if m == 5 else None
            assert p is not None, ("P6 uncovered", E, a, b)
            assert not any(ok_path(Ms, [a, *q, b]) for R in [[v for v in V7 if v not in (a, b)]] for q in itertools.permutations(R, 4))
            nE += 1
        if max(deg.values(), default=0) >= 5: continue
        for S in itertools.combinations(V7, 4):
            nAH += 1
            if shortcutB(Ms, S): nB += 1; continue
            if shortcutC(Ms, S): nC += 1; continue
            hit = None
            for nm, (TE, tS, s) in RES_AH.items():
                if len(TE) != m: continue
                p = iso_to(E, S, (TE, tS))
                if p is not None:
                    inv = {p[v]: v for v in V7}
                    s2 = [inv[v] for v in s]
                    assert s2[0] in S and s2[-1] in S and ok_path(Ms, s2)
                    hit = nm; break
            assert hit, ("AH uncovered", E, S)
            nAres += 1; resA_used[hit] += 1
print(f"P6: labeled (M,pair) = {nA+nR+nE}: shortcutA {nA}, residual {nR} {dict(resP_used)}, pendant exception {nE}")
print(f"AH: labeled (M,S) non-pendant = {nAH}: shortcutB {nB}, shortcutC {nC}, residual {nAres} {dict(resA_used)}")
assert nA + nR + nE == 27896 * 21 and nE == 42
print("OK lemma7a_hand")
