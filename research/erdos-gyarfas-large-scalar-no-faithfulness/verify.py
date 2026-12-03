#!/usr/bin/env python3
"""Exact recurrence, Sylvester resultants and finite-field gcd certificates."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import json
import sympy as s

x = s.symbols("x")
PATHS = ((0,2,1,0), (0,3,1,0), (0,1,2,0), (0,1,3,0))
CHARTS = json.loads(Path(__file__).with_name("charts.json").read_text())
assert sorted(map(int, CHARTS)) == list(range(-3, 5))

def inv(word):
    return [k ^ 2 for k in reversed(word)]

def word(word):
    assert word and all(0 <= k < 4 for k in word)
    assert word.count(0) == word.count(2) and word.count(1) == word.count(3)

def curve(u, v):
    walk = [0]
    for k in u + v + inv(u) + inv(v):
        for z in PATHS[k][1:]:
            if len(walk) >= 2 and walk[-2] == z:
                walk.pop()
            else:
                walk.append(z)
    while len(walk) >= 4 and walk[1] == walk[-2]:
        walk = walk[1:-1]
    assert walk[-1] == walk[0] and len(walk)-1 == 64
    return list(zip(walk, walk[1:]))

@lru_cache(None)
def cyclo(m):
    return s.Poly(s.cyclotomic_poly(m, x), x)

def profile(row, slope):
    u, v = row["x"], row["y"]
    word(u); word(v)
    states, a, f = [], 0, defaultdict(int)
    for w, z in curve(u, v):
        states.append((w, a, dict(f)))
        assert set((w,z)) in ({0,1},{0,2},{1,2},{0,3},{1,3})
        if (w,z) == (2,1): a += 1
        if (w,z) == (1,2): a -= 1
        if (w,z) == (3,1):
            f[a] += 1
            a += slope
        if (w,z) == (1,3):
            a -= slope
            f[a] -= 1
    assert a == 0 and not any(f.values())
    all_p, bad, maxdiff = set(), set(), 0
    for (v, a, f), (w, b, g) in combinations(states, 2):
        if v != w: continue
        if a != b:
            maxdiff = max(maxdiff, abs(a-b))
            continue
        p = {i:f.get(i,0)-g.get(i,0) for i in f.keys() | g.keys()}
        p = {i:c for i,c in p.items() if c}
        assert p
        low = min(p)
        P = s.Poly.from_dict({(i-low,):c for i,c in p.items()}, x)
        if P.LC() < 0: P = -P
        all_p.add(P)
        c, Q = P.primitive()
        if c & (c-1):
            bad.add(s.Poly(c,x))
        for order in range(1,16):
            C = cyclo(order)
            while Q.degree() >= C.degree():
                q, r = Q.div(C)
                if not r.is_zero: break
                Q = q
        if Q.degree() > 0:
            bad.add(Q)
    assert maxdiff < 16
    return all_p, bad, maxdiff

def exceptional(A, B):
    out = set()
    for a,b in product(A,B):
        assert a.degree() > 0 and b.degree() > 0
        R = abs(int(a.resultant(b)))
        assert R
        for p in s.factorint(R):
            if p == 2: continue
            G = s.gcd(a.set_modulus(p), b.set_modulus(p))
            assert not G.is_zero
            for d in range(1, G.degree()+1):
                for m in s.divisors(p**d - 1):
                    if m >= 16 and s.gcd(G, cyclo(m).set_modulus(p)).degree() > 0:
                        out.add((int(p),int(m)))
    return out

def finite_atlas(C,p,m):
    # These exceptional orders divide p-1, so every root is in F_p itself.
    assert (p-1) % m == 0
    roots = [r for r in range(1,p) if pow(r,m,p) == 1 and
             all(pow(r,m//d,p) != 1 for d in s.factorint(m))]
    assert len(roots) == s.totient(m)
    for r in roots:
        assert any(all(int(P.eval(r)) % p != 0 for P in F) for F,_,_ in C)
    return len(roots)

summaries = []
for t in range(-3,5):
    P = [profile(r,t) for r in CHARTS[str(t)]]
    if len(P) == 1:
        assert not P[0][1]
        special = set()
    else:
        special = exceptional(P[0][1], P[1][1])
        assert all(finite_atlas(P[2:],p,m) for p,m in special)
    summaries.append((t,len(P), max(a[2] for a in P), sorted(special)))

assert summaries[3][3] == []
assert summaries[4][3] == [(17,16), (19,18)]
print(summaries)
