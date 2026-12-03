# Neon brainstorm/plan, not a proof; native review pending
"""Targeted measurements for (1,6), (2,5), (3,4) partitions & survivors, (4,3) Aut(F) + hard-vector probe, (5,2) Lemma Q3, and (7,0) structure."""

import itertools
import time
import collections
import subprocess
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

D = 9
GENC8D7 = "/workspace/research/STRC6/k4d10/tools/nauty2_8_9/genc8d7"
ATLAS = {u: [(gi, g) for gi, g in enumerate(graph_atlas_g()) if g.number_of_nodes() == u] for u in range(2, 8)}
CONN = {u: [g for _, g in ATLAS[u] if nx.is_connected(g)] for u in range(2, 8)}

def load_g6(path):
    res = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"): continue
            res.append(nx.from_graph6_bytes(line.encode()))
    return res

def paths_k_mask(G, k):
    nodes = list(G.nodes()); idx = {u: i for i, u in enumerate(nodes)}; n = len(nodes)
    adj = [0] * n
    for u, v in G.edges():
        a, b = idx[u], idx[v]; adj[a] |= (1 << b); adj[b] |= (1 << a)
    P = set()
    for s in range(n):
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

def min_vc_ge2(G):
    E = list(G.edges())
    if not E: return False
    return not any(all(v in e for e in E) for v in G.nodes())

def pair_cross_kills(A, B):
    # Disjoint components A, B in H-U: if tau(A) >= 2 and tau(B) >= 2, strong clique gives 2-matching
    # between non-isolated vertices of A and B. Check if EVERY pair in A and EVERY pair in B have ja + jb == 8.
    if not (min_vc_ge2(A) and min_vc_ge2(B)):
        return False
    An = [v for v in A.nodes() if A.degree(v) >= 1]
    Bn = [v for v in B.nodes() if B.degree(v) >= 1]
    Asub = A.subgraph(An); Bsub = B.subgraph(Bn)
    def pair_lens(sub):
        ns = list(sub.nodes()); m = len(ns)
        pl = [[0]*m for _ in range(m)]
        for k in range(2, min(m, 6) + 1):
            for a, b in paths_k_mask(sub, k):
                pl[a][b] |= (1 << k); pl[b][a] |= (1 << k)
        return m, pl
    mA, plA = pair_lens(Asub); mB, plB = pair_lens(Bsub)
    for a1 in range(mA):
        for a2 in range(a1 + 1, mA):
            maskA = plA[a1][a2]
            needB = 0
            for k in range(2, 7):
                if (maskA >> k) & 1: needB |= (1 << (8 - k))
            for b1 in range(mB):
                for b2 in range(b1 + 1, mB):
                    if not (plB[b1][b2] & needB):
                        return False
    return True

def cut_split_kills_sc(G):
    for s in nx.articulation_points(G):
        H = G.copy(); H.remove_node(s)
        comps = sorted(nx.connected_components(H), key=len, reverse=True)
        if len(comps) < 2: continue
        if pair_cross_kills(H.subgraph(comps[0]), H.subgraph(set().union(*comps[1:]))):
            return True
    return False

def qh_analyse(G):
    nodes = list(G.nodes()); n = len(nodes); idx = {u: i for i, u in enumerate(nodes)}
    edges = [(idx[u], idx[v]) for u, v in G.edges()]
    P7 = paths_k_mask(G, 7); P6 = paths_k_mask(G, 6)
    p7_adj = [0]*n; p6_adj = [0]*n
    for a, b in P7: p7_adj[a] |= (1<<b); p7_adj[b] |= (1<<a)
    for a, b in P6: p6_adj[a] |= (1<<b); p6_adj[b] |= (1<<a)
    free = []
    def enum_free(v, cur, blk):
        free.append(cur)
        for u in range(v, n):
            if not ((blk >> u) & 1): enum_free(u+1, cur|(1<<u), blk|p7_adj[u])
    enum_free(0, 0, 0)
    A = max(m.bit_count() for m in free)
    p6_of = []
    for S in free:
        nb = 0; tmp = S
        while tmp: lsb = tmp & -tmp; nb |= p6_adj[lsb.bit_length()-1]; tmp ^= lsb
        p6_of.append(nb)
    def is_cov(mask):
        return all(((mask>>a)&1) or ((mask>>b)&1) for a, b in edges)
    pairOK = False
    for i, S in enumerate(free):
        nbS = p6_of[i]
        for j in range(i, len(free)):
            if not (free[j] & nbS) and is_cov(S | free[j]):
                pairOK = True; break
        if pairOK: break
    return A, pairOK

print("=== 1. Cell (1,6) analysis: n=12 e=31..32 + cut-splits 7+7, 8+6 + [3,3] ===")
# Check [3,3]: (K7-4) + (K7-4)
k7m4 = [g for g in CONN[7] if g.number_of_edges() == 17]
ok33 = sum(1 for i in range(len(k7m4)) for j in range(i, len(k7m4)) if pair_cross_kills(k7m4[i], k7m4[j]))
tot33 = len(k7m4) * (len(k7m4) + 1) // 2
print(f"  (1,6)[3,3] (K7-4)+(K7-4): {ok33}/{tot33} killed by cross 2-matching (SC-cut)!")

# Check 7+7 cut-vertex split (both sides 7v e=17, remove cut vertex s -> 6v with >= 11 edges):
# Any 6v graph with >= 11 edges (K6 minus <= 4 edges): check if pair_cross_kills holds for ALL pairs of 6v graphs with >= 11 edges!
g6_ge11 = [g for _, g in ATLAS[6] if g.number_of_edges() >= 11]
ok77 = sum(1 for i in range(len(g6_ge11)) for j in range(i, len(g6_ge11)) if pair_cross_kills(g6_ge11[i], g6_ge11[j]))
tot77 = len(g6_ge11) * (len(g6_ge11) + 1) // 2
print(f"  (1,6)[6] cut 7+7 (6v>=11 vs 6v>=11): {ok77}/{tot77} killed by cross 2-matching!")

# Check 8+6 cut-vertex split (8v e=19 + 6v e=15 -> after removing s: 7v with >=12 edges vs K5!):
# Wait: on 8v e=19, s has deg <= 9 - 5 = 4 (since deg in K6 is 5!), so 8v-s has 7v with >= 19-4 = 15 edges!!
g7_ge15 = [g for _, g in ATLAS[7] if g.number_of_edges() >= 15]
K5 = nx.complete_graph(5)
ok86 = sum(1 for g in g7_ge15 if pair_cross_kills(g, K5))
print(f"  (1,6)[6] cut 8+6 (7v>=15 vs K5): {ok86}/{len(g7_ge15)} killed by cross 2-matching!")

# Check n=12, e=31, 32 connected AND disconnected (via genc8d7 -D9)
for e in [32, 31]:
    t0 = time.time()
    p = subprocess.run([GENC8D7, "-q", "-D9", "12", f"{e}:{e}"], capture_output=True, text=True, timeout=45)
    lines = [l.strip() for l in p.stdout.splitlines() if l.strip()]
    gs = [nx.from_graph6_bytes(l.encode()) for l in lines]
    # Note: disconnected n=12 e>=31 -> check pair_cross_kills on components; connected -> cut_split_kills_sc
    killed = 0; surv = []
    for g in gs:
        if not nx.is_connected(g):
            comps = sorted(nx.connected_components(g), key=len, reverse=True)
            if pair_cross_kills(g.subgraph(comps[0]), g.subgraph(set().union(*comps[1:]))):
                killed += 1
            else:
                surv.append(g)
        else:
            if cut_split_kills_sc(g):
                killed += 1
            else:
                surv.append(g)
    print(f"  (1,6) 12v (all, not just conn) e={e}: total={len(gs)}, SC-cut/disc killed={killed}, SURV={len(surv)} ({time.time()-t0:.2f}s)")
    for g in surv[:5]:
        print("    surv:", sorted(d for _,d in g.degree()), "conn=", nx.is_connected(g), "blocks=", sorted([len(b) for b in nx.biconnected_components(g)], reverse=True))

print("\n=== 2. Cell (2,5) survivors & disconnected partitions ===")
# Inspect the 3 n=11 e=25 survivors!
gs11_25 = load_g6("/tmp/k4d9/d7_n11_e25.g6")
surv11 = []
for g in gs11_25:
    if cut_split_kills_sc(g): continue
    A, pairOK = qh_analyse(g)
    if (not pairOK) and (2 * A < 43 - 25): continue
    surv11.append((g, A, pairOK))
print(f"  (2,5) n=11 e=25 survivors ({len(surv11)}):")
for g, A, pok in surv11:
    print(f"    degs={sorted((d for _,d in g.degree()), reverse=True)} A={A} pairOK={pok} biconn={nx.is_biconnected(g)} blocks={sorted([len(b) for b in nx.biconnected_components(g)], reverse=True)}")

# Check (2,5)[3,2]: (7v 15..17) + (5v 8..10) and (6v 15) + (5v 10)
tot32 = kill32 = 0
for e7 in [15, 16, 17]:
    g7s = [g for g in CONN[7] if g.number_of_edges() == e7]
    for e5 in range(max(8, 25 - e7), 11):
        g5s = [g for g in CONN[5] if g.number_of_edges() == e5]
        for a in g7s:
            for b in g5s:
                tot32 += 1
                if pair_cross_kills(a, b): kill32 += 1
# 6v+5v: K6 + K5
tot32 += 1
if pair_cross_kills(nx.complete_graph(6), K5): kill32 += 1
print(f"  (2,5)[3,2] (e>=25): {kill32}/{tot32} killed by cross 2-matching!")

# Check (2,5)[4,1]: 9v e=22 (unique!) + K3
g9_22 = load_g6("/tmp/k4d9/d7_n9_e22.g6")[0]
K3 = nx.complete_graph(3)
print(f"  (2,5)[4,1] (9v e=22 + K3, unique): pair_cross_kills={pair_cross_kills(g9_22, K3)}, QH(9v+K3)={qh_analyse(nx.disjoint_union(g9_22, K3))}")

print("\n=== 3. Cell (3,4) disconnected partitions ([2,2], [2,1,1], [3,1]) & 9v survivor anatomy ===")
# [2,2]: two components of 4 or 5 vertices with e1+e2 >= 16
tot22 = kill22 = qh22 = 0
c45 = [g for g in CONN[4] + CONN[5] if g.number_of_edges() >= 6]
for i in range(len(c45)):
    for j in range(i, len(c45)):
        e = c45[i].number_of_edges() + c45[j].number_of_edges()
        if e < 16: continue
        tot22 += 1
        if pair_cross_kills(c45[i], c45[j]): kill22 += 1
        else:
            A, pok = qh_analyse(nx.disjoint_union(c45[i], c45[j]))
            if (not pok) and 3*A < 43 - min(3, e - 16) - e: qh22 += 1
print(f"  (3,4)[2,2] (e>=16): total={tot22}, SC-cut killed={kill22}, QH killed={qh22}, SURV={tot22-kill22-qh22}")

# [2,1,1]: K5 + K3 + K3 (e=16, unique!)
print(f"  (3,4)[2,1,1] (K5+K3+K3, unique e=16): pair_cross_kills(K5, K3+K3)={pair_cross_kills(K5, nx.disjoint_union(K3, K3))}")

# [3,1]: (6v or 7v, e1) + (2v or 3v, e2) with e1+e2 >= 16 (and e1 <= 17)
tot31 = kill31 = qh31 = 0
c67 = [g for g in CONN[6] + CONN[7] if 13 <= g.number_of_edges() <= 17]
c23 = CONN[2] + CONN[3]
for g1 in c67:
    for g2 in c23:
        e = g1.number_of_edges() + g2.number_of_edges()
        if e < 16: continue
        tot31 += 1
        if pair_cross_kills(g1, g2): kill31 += 1
        else:
            A, pok = qh_analyse(nx.disjoint_union(g1, g2))
            if (not pok) and 3*A < 43 - min(3, e - 16) - e: qh31 += 1
print(f"  (3,4)[3,1] (e>=16): total={tot31}, SC-cut killed={kill31}, QH killed={qh31}, SURV={tot31-kill31-qh31}")

# Anatomy of the 216 9v survivors of (3,4)
hub3_cnt = hub2_cnt = other_cnt = 0
hub_degs = collections.Counter()
for e in [21, 20, 19, 18, 17, 16]:
    gs = load_g6(f"/tmp/k4d9/d7_n9_e{e}.g6")
    min_need = 43 - min(3, e - 16) - e
    for g in gs:
        if cut_split_kills_sc(g): continue
        A, pok = qh_analyse(g)
        if (not pok) and 3*A < min_need: continue
        # Check if g has 3 vertices covering all edges (vertex cover <= 3, i.e. 3-hub + 6 independent leaves!)
        is_vc3 = any(all(u in H or v in H for u, v in g.edges()) for H in itertools.combinations(g.nodes(), 3))
        if is_vc3: hub3_cnt += 1
        else:
            other_cnt += 1
            hub_degs[tuple(sorted((d for _,d in g.degree()), reverse=True)[:4])] += 1
print(f"  (3,4) 9v QH-survivors (216): 3-hub (tau<=3)={hub3_cnt}, NON-3-hub={other_cnt} (top-4 degs: {hub_degs.most_common(6)})")

print("\n=== 4. Cell (5,2) Lemma-Q residues (e=9,10): check Lemma Q3 (F-K3 with n >= 8,8,8 or 7,7,7) ===")
# Check all 26 Lemma-Q residues from fast_abs.py
for e in [9, 10]:
    bad_lq = []
    for gi, g in ATLAS[5]:
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        d = [g.degree(x) for x in range(5)]
        cap = [min(D, D - 4 + d[x]) for x in range(5)]
        need = 43 - (10 - len(F)) - e
        if sum(cap) < need: continue
        G = {x: [y for y in range(5) if y != x and (min(x,y), max(x,y)) not in F] for x in range(5)}
        # plain sdr
        for n in itertools.product(*[range(c + 1) for c in cap]):
            if sum(n) != need: continue
            if any(n[x] >= 3 and n[z] >= 3 for y in range(5) for x, z in itertools.combinations(G[y], 2)): continue
            # Check F-K3 with n >= (8,8,8) or (7,8,9) etc.
            # Lemma Q3 needs: x,y,z pairwise in F with c(x,y)>=5, c(y,z)>=5, c(x,z)>=6 (i.e. n_y>=7, n_x>=8, n_z>=8)
            q3 = False
            for x, y, z in itertools.permutations(range(5), 3):
                if (min(x,y),max(x,y)) in F and (min(y,z),max(y,z)) in F and (min(x,z),max(x,z)) in F:
                    if n[y] >= 7 and n[x] >= 8 and n[z] >= 8:
                        q3 = True; break
            if not q3:
                bad_lq.append((gi, sorted(F), n))
    print(f"  (5,2) Lemma-Q e={e}: remaining after Lemma Q3 (n>=7,8,8 on F-triangle) = {len(bad_lq)} {bad_lq[:3]}")

print("\n=== 5. Cell (4,3): Aut(F) orbit reduction of the 10,235 open vectors ===")
# Compute exact orbit count under Aut(F)
def aut_orbits(F_edges, vecs):
    G = nx.Graph(); G.add_nodes_from(range(4)); G.add_edges_from(F_edges)
    auts = [p for p in itertools.permutations(range(4)) if all(G.has_edge(p[a], p[b]) == G.has_edge(a, b) for a, b in itertools.combinations(range(4), 2))]
    orbits = set()
    for m in vecs:
        canon = min(tuple(m[p[i]] for i in range(4)) for p in auts)
        orbits.add(canon)
    return len(orbits)

# Recompute ext4 orbit counts per e=10..17 self-contained
cyc4 = []
for L in range(3, 5):
    for S in itertools.combinations(range(4), L):
        for p in itertools.permutations(S[1:]):
            if p[0] < p[-1]:
                c = (S[0],) + p
                es = tuple((min(c[i], c[(i+1)%L]), max(c[i], c[(i+1)%L])) for i in range(L))
                cyc4.append((L, es))

def ext4_ok(F, m, cap):
    c = {(x,y): max(0, min(m[x], m[y])-2) for x, y in itertools.combinations(range(4), 2) if (x,y) in F}
    r = {}
    for x, y in itertools.combinations(range(4), 2):
        best = c.get((x,y), 0)
        for v in range(4):
            if v in (x,y): continue
            k1 = (x,v) if x < v else (v,x); k2 = (y,v) if y < v else (v,y)
            if k1 in c and k2 in c: best = max(best, c[k1]+c[k2]-cap[v])
        r[(x,y)] = best
    for L, es in cyc4:
        nc = 8 - L
        if nc < 0 or nc > L: continue
        fe = [e for e in es if e in F]; ge = [e for e in es if e not in F]
        ex = nc - len(fe)
        if ex < 0 or ex > len(ge): continue
        rs = sorted([r[e] for e in fe] + (sorted((r[e] for e in ge), reverse=True)[:ex] if ex else []))
        if all(rs[i] >= i+1 for i in range(nc)): return True
    return False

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
        if 10 <= e <= 13:
            Qs43.append((f"D53_{e}_{i5}_{i3}", 8, list(g5.edges()) + [(a+5,b+5) for a,b in g3.edges()], "5+3"))
for i5, g5 in enumerate(CONN[5]):
    e = g5.number_of_edges() + 1
    if 10 <= e <= 11:
        Qs43.append((f"D52_{e}_{i5}", 7, list(g5.edges()) + [(5,6)], "5+2"))

tot_orb_vecs = 0
for e in range(10, 18):
    by_F = collections.defaultdict(list)
    for gi, g in ATLAS[4]:
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        dF = [g.degree(x) for x in range(4)]
        cap = [min(D, D - 3 + dF[x]) for x in range(4)]
        need = 43 - (6 - len(F)) - e
        if sum(cap) < need: continue
        for m in itertools.product(*[range(c+1) for c in cap]):
            if sum(m) == need and not ext4_ok(F, m, cap):
                by_F[gi].append((F, m))
    orb_by_F = {gi: aut_orbits(vecs[0][0], [m for _, m in vecs]) for gi, vecs in by_F.items()}
    raw_by_F = {gi: len(vecs) for gi, vecs in by_F.items()}
    e_raw = e_orb = 0
    for name, q, cq, shape in Qs43:
        if len(cq) != e: continue
        G = nx.Graph(); G.add_nodes_from(range(q)); G.add_edges_from(cq)
        A, pok = qh_analyse(G) if q >= 7 else (q, True)
        for gi, vecs in by_F.items():
            if (not pok) and all(max(m) > A for _, m in vecs): continue
            e_raw += raw_by_F[gi]; e_orb += orb_by_F[gi]
    tot_orb_vecs += e_orb
    print(f"  (4,3) e={e:2d}: open raw_vecs={e_raw:5d} -> Aut(F)-orbits={e_orb:5d} (factor {e_raw/e_orb if e_orb else 0:.2f}x)")
print(f"  TOTAL (4,3) open Aut(F)-orbit vectors = {tot_orb_vecs} (vs 10,235 raw)")
