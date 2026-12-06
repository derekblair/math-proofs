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

print("=== 1. (4,3) Distinct QH-open Q's & orbit breakdown by shape and F ===")
orb_by_shape = collections.Counter()
open_Q_by_shape = collections.Counter()
open_Q_by_e = collections.Counter()
orb_by_F = collections.Counter()
# Check also how many C7 QH-open Q's have a degree-1 vertex (pendant!) or tau<=2
pendant_open_7 = 0

by_e_F = {}
for e in range(10, 18):
    d = collections.defaultdict(list)
    for gi, g in ATLAS[4]:
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        dF = [g.degree(x) for x in range(4)]
        cap = [min(D, D - 3 + dF[x]) for x in range(4)]
        need = 43 - (6 - len(F)) - e
        if sum(cap) < need: continue
        auts = [p for p in itertools.permutations(range(4)) if all(g.has_edge(p[a], p[b]) == g.has_edge(a, b) for a, b in itertools.combinations(range(4), 2))]
        seen = set()
        for m in itertools.product(*[range(c+1) for c in cap]):
            if sum(m) == need and not ext4_ok(F, m, cap):
                canon = min(tuple(m[p[i]] for i in range(4)) for p in auts)
                if canon not in seen: seen.add(canon); d[gi].append((F, canon))
    by_e_F[e] = d

# Also check which 5+3 Q's are killed by SC-cut!
def min_vc_ge2(G):
    E = list(G.edges())
    return bool(E) and not any(all(v in e for e in E) for v in G.nodes())
def pair_cross_kills(A, B):
    if not (min_vc_ge2(A) and min_vc_ge2(B)): return False
    An = [v for v in A.nodes() if A.degree(v) >= 1]; Bn = [v for v in B.nodes() if B.degree(v) >= 1]
    Asub = A.subgraph(An); Bsub = B.subgraph(Bn)
    def plens(sub):
        ns = list(sub.nodes()); idx = {v: i for i, v in enumerate(ns)}; m = len(ns)
        cq = [(idx[u], idx[v]) for u, v in sub.edges()]
        pl = [[0]*m for _ in range(m)]
        for k in range(2, min(m, 6) + 1):
            for a, b in paths_k_q(m, cq, k): pl[a][b] |= (1<<k); pl[b][a] |= (1<<k)
        return m, pl
    mA, plA = plens(Asub); mB, plB = plens(Bsub)
    for a1 in range(mA):
        for a2 in range(a1 + 1, mA):
            maskA = plA[a1][a2]
            needB = sum(1 << (8 - k) for k in range(2, 7) if (maskA >> k) & 1)
            for b1 in range(mB):
                for b2 in range(b1 + 1, mB):
                    if not (plB[b1][b2] & needB): return False
    return True

d53_killed = 0; d53_tot = 0
for name, q, cq, shape in Qs43:
    e = len(cq)
    A, pok = qh_analyse_q(q, cq)
    if shape == "5+3":
        d53_tot += 1
        G = nx.Graph(); G.add_nodes_from(range(q)); G.add_edges_from(cq)
        if pair_cross_kills(G.subgraph(range(5)), G.subgraph(range(5, 8))):
            d53_killed += 1
    any_open = False
    for gi, vecs in by_e_F[e].items():
        if (not pok) and all(max(m) > A for _, m in vecs): continue
        any_open = True
        orb_by_shape[shape] += len(vecs)
        orb_by_F[gi] += len(vecs)
    if any_open:
        open_Q_by_shape[shape] += 1
        open_Q_by_e[e] += 1
        if shape == "7":
            degs = [0]*7
            for a, b in cq: degs[a] += 1; degs[b] += 1
            if min(degs) == 1: pendant_open_7 += 1

print(f"  Distinct QH-open Q's: {sum(open_Q_by_shape.values())} / {len(Qs43)} | by shape: {dict(open_Q_by_shape)} | by e: {sorted(open_Q_by_e.items())}")
print(f"  7v QH-open Q's having a degree-1 pendant: {pendant_open_7} / {open_Q_by_shape['7']}")
print(f"  5+3 Q's killed by SC-cut (cross 2-matching): {d53_killed} / {d53_tot}")
print(f"  Orbit vectors by shape: {dict(orb_by_shape)}")
print(f"  Orbit vectors by F_id (top 11): {orb_by_F.most_common(11)}")
# Print what each F_id is (num F edges, G[U] structure)
for gi, cnt in orb_by_F.most_common(11):
    g = dict(ATLAS[4])[gi]
    print(f"    F_id={gi:2d} |F|={g.number_of_edges()} |E(G[U])|={6-g.number_of_edges()} F={sorted(g.edges())} -> {cnt} orbit vecs")

# --- 2. Check (2,5)[3,2] 4 remaining pairs ---
print("\n=== 2. (2,5)[3,2] 4 pairs not killed by SC-cut ===")
for e7 in [15, 16, 17]:
    g7s = [g for g in CONN[7] if g.number_of_edges() == e7]
    for e5 in range(max(8, 25 - e7), 11):
        g5s = [g for g in CONN[5] if g.number_of_edges() == e5]
        for i7, a in enumerate(g7s):
            for i5, b in enumerate(g5s):
                if not pair_cross_kills(a, b):
                    U = nx.disjoint_union(a, b)
                    A, pok = qh_analyse_q(12, list(U.edges()))
                    print(f"  7v(e={e7}, degs={sorted(d for _,d in a.degree())}) + 5v(e={e5}, degs={sorted(d for _,d in b.degree())}): QH A={A}, pairOK={pok}")

# --- 3. (7,0) residual 305 vectors: check Class 1 & Class 5 generalizations and Aut(F) orbit count ---
print("\n=== 3. (7,0) residual 305 vectors: Aut(F) orbits & Class 1 / Class 5 / fan-type coverage ===")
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

# Wait: also a K3P lemma (v0 non-adj to a,b,c where a,b,c form a K3 in G[U], and an extra vertex d ~ a in G[U] or d non-adj to v0):
# Actually Class 5 ALREADY covers a,b,c forming a K3 (since K3 contains a 2-path a-b-c)!
# Also check a 3-vertex path a-b-c-d in G[U] with v0 non-adj to a and d: v0 - x - a - b - c - d - y - z... that's 7v unless 2 connectors!
# Let's count how many of the 305 vectors / 50 F-classes survive Class 5 AND compute their Aut(F) orbit count!
rem_raw = 0; rem_orb = 0; rem_F = 0
rem_after_c5_raw = 0; rem_after_c5_orb = 0; rem_after_c5_F = 0
sample_rem = []

for gi, g in ATLAS[7]:
    if g.number_of_edges() == 0: continue
    F = {(min(a,b), max(a,b)) for a, b in g.edges()}
    dF = [g.degree(x) for x in range(7)]
    cap = [min(D, D - 6 + dF[x]) for x in range(7)]
    need = 43 - (21 - len(F))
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
    if not vecs: continue
    # filter ext7 + k4p
    v1 = [m for m in vecs if not ext7_ok(F, m, cap) and not k4p_ok(F, m, cap)]
    if not v1: continue
    rem_raw += len(v1); rem_F += 1
    # filter class 5
    v2 = [m for m in v1 if not class5_ok(F, m, cap)]
    # Aut(F) orbits via networkx GraphMatcher
    auts = list(nx.algorithms.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
    o1 = {min(tuple(m[p[i]] for i in range(7)) for p in auts) for m in v1}
    rem_orb += len(o1)
    if v2:
        o2 = {min(tuple(m[p[i]] for i in range(7)) for p in auts) for m in v2}
        rem_after_c5_raw += len(v2); rem_after_c5_orb += len(o2); rem_after_c5_F += 1
        if len(sample_rem) < 8:
            gu_e = 21 - len(F)
            sample_rem.append((gi, gu_e, len(o2), next(iter(o2)), tuple(cap)))

print(f"  (7,0) after ext7+K4P/K4P': {rem_raw} raw / {rem_orb} Aut(F)-orbits ({rem_F} F-classes)")
print(f"  (7,0) after +Class5      : {rem_after_c5_raw} raw / {rem_after_c5_orb} Aut(F)-orbits ({rem_after_c5_F} F-classes)")
for s in sample_rem:
    print(f"    sample F_id={s[0]:4d} e(G[U])={s[1]:2d} orbs={s[2]:2d} m={s[3]} cap={s[4]}")
