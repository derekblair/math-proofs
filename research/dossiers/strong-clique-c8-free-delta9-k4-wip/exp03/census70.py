# exp03: native; reuses /tmp/k4d9/exp_final_check.py (Neon) definitions; feasibility only
# Neon brainstorm/plan, not a proof; native review pending
"""Final targeted checks: (4,3) spike anatomy & shape breakdown, (7,0) residual classification, (2,5)[3,2] 4 pairs."""

import itertools
import random
import collections
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

D = 9
ATLAS = {u: [(gi, g) for gi, g in enumerate(graph_atlas_g()) if g.number_of_nodes() == u] for u in range(2, 8)}
CONN = {u: [g for _, g in ATLAS[u] if nx.is_connected(g)] for u in range(2, 8)}

# --- 1. (4,3) spike anatomy: breakdown of 4,888 orbit vectors by shape and F, plus test 40 random vectors tracking shape/e/F ---
def paths_k_q(q, cq, k):
    adj = [0] * q
    for a, b in cq: adj[a] |= (1 << b); adj[b] |= (1 << a)
    P = set()
    for s in range(q):
        stack = [(s, 1 << s, 1)]
        while stack:
            x, mask, d = stack.pop()
            if d == k:
                if s < x: P.add((s, x))
                continue
            rem = adj[x] & ~mask
            while rem:
                lsb = rem & -rem; y = lsb.bit_length() - 1; rem ^= lsb
                stack.append((y, mask | lsb, d + 1))
    return P

def bounds_U(u, F, m, cap):
    c = {(x,y): max(0, min(m[x], m[y])-2) for x, y in itertools.combinations(range(u), 2) if (x,y) in F}
    r = {}
    for x, y in itertools.combinations(range(u), 2):
        best = c.get((x,y), 0)
        for v in range(u):
            if v in (x,y): continue
            k1 = (x,v) if x < v else (v,x); k2 = (y,v) if y < v else (v,y)
            if k1 in c and k2 in c: best = max(best, c[k1]+c[k2]-cap[v])
        r[(x,y)] = best
    return r

cyc4 = []
for L in range(3, 5):
    for S in itertools.combinations(range(4), L):
        for p in itertools.permutations(S[1:]):
            if p[0] < p[-1]:
                c = (S[0],) + p
                cyc4.append((L, tuple((min(c[i], c[(i+1)%L]), max(c[i], c[(i+1)%L])) for i in range(L))))

def ext4_ok(F, m, cap):
    r = bounds_U(4, F, m, cap)
    for L, es in cyc4:
        nc = 8 - L
        if nc < 0 or nc > L: continue
        fe = [e for e in es if e in F]; ge = [e for e in es if e not in F]
        ex = nc - len(fe)
        if ex < 0 or ex > len(ge): continue
        rs = sorted([r[e] for e in fe] + (sorted((r[e] for e in ge), reverse=True)[:ex] if ex else []))
        if all(rs[i] >= i+1 for i in range(nc)): return True
    return False

def qh_analyse_q(q, cq):
    if q < 7: return q, True
    P7 = paths_k_q(q, cq, 7); P6 = paths_k_q(q, cq, 6)
    p7_adj = [0]*q; p6_adj = [0]*q
    for a, b in P7: p7_adj[a] |= (1<<b); p7_adj[b] |= (1<<a)
    for a, b in P6: p6_adj[a] |= (1<<b); p6_adj[b] |= (1<<a)
    free = []
    def ef(v, cur, blk):
        free.append(cur)
        for u in range(v, q):
            if not ((blk>>u)&1): ef(u+1, cur|(1<<u), blk|p7_adj[u])
    ef(0, 0, 0)
    A = max(x.bit_count() for x in free)
    p6_of = []
    for S in free:
        nb = 0; tmp = S
        while tmp: lsb = tmp & -tmp; nb |= p6_adj[lsb.bit_length()-1]; tmp ^= lsb
        p6_of.append(nb)
    def cov(m): return all(((m>>a)&1) or ((m>>b)&1) for a, b in cq)
    for i, S in enumerate(free):
        nbS = p6_of[i]
        for j in range(i, len(free)):
            if not (free[j] & nbS) and cov(S | free[j]): return A, True
    return A, False

# Check how many Qs of each shape in (4,3) are QH-open (at least 1 F-class open)
Qs43 = []
for idx, g in enumerate(CONN[7]):
    e = g.number_of_edges()
    if 10 <= e <= 17: Qs43.append((f"C7_{e}_{idx}", 7, list(g.edges()), "7"))
for idx, g in enumerate(CONN[6]):
    e = g.number_of_edges()
    if 10 <= e <= 15: Qs43.append((f"C6_{e}_{idx}", 6, list(g.edges()), "6"))
for i5, g5 in enumerate(CONN[5]):
    for i3, g3 in enumerate(CONN[3]):
        e = g5.number_of_edges() + g3.number_of_edges()
        if 10 <= e <= 13: Qs43.append((f"D53_{e}_{i5}_{i3}", 8, list(g5.edges())+[(a+5,b+5) for a,b in g3.edges()], "5+3"))
for i5, g5 in enumerate(CONN[5]):
    e = g5.number_of_edges() + 1
    if 10 <= e <= 11: Qs43.append((f"D52_{e}_{i5}", 7, list(g5.edges())+[(5,6)], "5+2"))

cyc7 = []
for L in range(3, 8):
    for S in itertools.combinations(range(7), L):
        for p in itertools.permutations(S[1:]):
            if p[0] < p[-1]:
                c = (S[0],) + p
                cyc7.append((L, tuple((min(c[i], c[(i+1)%L]), max(c[i], c[(i+1)%L])) for i in range(L))))

def ext7_ok(F, m, cap):
    r = bounds_U(7, F, m, cap)
    for L, es in cyc7:
        nc = 8 - L
        if nc < 0 or nc > L: continue
        fe = [e for e in es if e in F]; ge = [e for e in es if e not in F]
        ex = nc - len(fe)
        if ex < 0 or ex > len(ge): continue
        rs = sorted([r[e] for e in fe] + (sorted((r[e] for e in ge), reverse=True)[:ex] if ex else []))
        if all(rs[i] >= i+1 for i in range(nc)): return True
    return False

def k4p_ok(F, m, cap):
    for K in itertools.combinations(range(7), 4):
        if any((a, b) in F for a, b in itertools.combinations(K, 2)): continue
        for v in range(7):
            if v in K: continue
            nn = [k for k in K if (min(k,v), max(k,v)) in F]
            if len(nn) in (3, 4):
                Rs = [max(0, min(m[k], m[v]) - 2) for k in nn]
                if min(Rs) >= 3 and sum(Rs) > cap[v]: return True
    return False

def class5_ok(F, m, cap):
    # Class 5 generalization: isolated-ish v0 (non-adj to a,b,c where a-b-c is a 2-path in G[U], i.e. ab, bc not in F):
    # Inside N_out(v0) (size <= cap[v0]): R_a, R_b, R_c >= ...;
    # Need |R_b cap R_a| >= 1, |R_b cap R_c| >= 2, |R_a| >= 3, |R_c| >= 4 (so pick c1 in R_b cap R_a, d1 in R_b cap R_c - c1,
    # a1 in R_a - {c1,d1}, b1 in R_c - {a1,c1,d1}: v0 - a1 - a - c1 - b - d1 - c - b1 - v0 is C8!).
    # Exact sufficient condition: v0 non-adj to a,b,c; a~b, b~c in G[U];
    # Ra = c(v0,a), Rb = c(v0,b), Rc = c(v0,c); i1 = Ra+Rb-cap[v0], i2 = Rb+Rc-cap[v0];
    # Need min(i1, i2) >= 1, max(i1, i2) >= 2 (so distinct c1, d1 exist), and min(Ra, Rc) >= 3, max(Ra, Rc) >= 4!
    for v0 in range(7):
        for b in range(7):
            if b == v0 or (min(v0,b), max(v0,b)) not in F: continue
            Rb = max(0, min(m[v0], m[b]) - 2)
            # neighbors of b in G[U] that are non-adj to v0
            nbrs = [x for x in range(7) if x != b and x != v0 and (min(b,x), max(b,x)) not in F and (min(v0,x), max(v0,x)) in F]
            for a, c in itertools.combinations(nbrs, 2):
                Ra = max(0, min(m[v0], m[a]) - 2)
                Rc = max(0, min(m[v0], m[c]) - 2)
                i1 = Ra + Rb - cap[v0]; i2 = Rb + Rc - cap[v0]
                if min(i1, i2) >= 1 and max(i1, i2) >= 2 and min(Ra, Rc) >= 3 and max(Ra, Rc) >= 4:
                    return True
    return False


# exp03 (native): (7,0) open-vector census vs the C_in deficit g = e(G[U]) - C_in (need = 43 - e(G[U]) + g).
import json, sys
G_MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
out = {}
for g_def in range(0, G_MAX + 1):
    raw = orb = ncls = 0; cls_list = []
    for gi, g in ATLAS[7]:
        if g.number_of_edges() == 0: continue
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        dF = [g.degree(x) for x in range(7)]
        cap = [min(D, D - 6 + dF[x]) for x in range(7)]
        eGU = 21 - len(F)
        if g_def > eGU: continue
        need = 43 - eGU + g_def
        if sum(cap) < need: continue
        fe_list = sorted({tuple(sorted(e for e in es if e in F)) for L, es in cyc7 if L + sum(1 for e in es if e in F) == 8}, key=len)
        suf = [0]*8
        for i in range(6, -1, -1): suf[i] = suf[i+1] + cap[i]
        cur = [0]*7; vecs = []
        def rec(i, rem):
            if i == 7:
                if rem == 0:
                    for fe in fe_list:
                        if all(sorted(min(cur[a], cur[b]) for a, b in fe)[k] >= k + 3 for k in range(len(fe))): return
                    vecs.append(tuple(cur))
                return
            lo = max(0, rem - suf[i+1]); hi = min(cap[i], rem)
            for v in range(lo, hi+1): cur[i] = v; rec(i+1, rem-v)
        rec(0, need)
        v1 = [m for m in vecs if not ext7_ok(F, m, cap) and not k4p_ok(F, m, cap)]
        if not v1: continue
        auts = list(nx.algorithms.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
        o1 = {min(tuple(m[p[i]] for i in range(7)) for p in auts) for m in v1}
        raw += len(v1); orb += len(o1); ncls += 1; cls_list.append((gi, eGU, len(o1)))
    out[g_def] = dict(raw=raw, orbits=orb, F_classes=ncls, classes=cls_list)
    print(f"g={g_def}: open raw={raw} orbits={orb} F-classes={ncls} eGU-range={sorted({c[1] for c in cls_list})}", flush=True)
json.dump(out, open("census70.json", "w"))
