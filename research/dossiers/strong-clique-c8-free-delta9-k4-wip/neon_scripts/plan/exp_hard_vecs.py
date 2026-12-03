# Neon brainstorm/plan, not a proof; native review pending
"""Experiment B: Critical feasibility probes for (4,3), (3,4), (5,2) Lemma Q3, (7,0), (2,5), and (1,6)."""

import itertools
import random
import time
import collections
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

D = 9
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
            if k1 in c and k2 in c:
                val = c[k1] + c[k2] - cap[v]
                if val > best: best = val
        r[(x,y)] = best
    return r

def genU_check(NU, F, m, q, cq, node_limit=200000):
    Fs = {tuple(sorted(e)) for e in F}
    cap = [D - sum(1 for e in itertools.combinations(range(NU), 2) if e not in Fs and x in e) for x in range(NU)]
    r = bounds_U(NU, Fs, m, cap)
    adjU = lambda a, b: (a, b) not in Fs if a < b else (b, a) not in Fs
    UP = {}
    for L in range(1, NU + 1):
        for seq in itertools.permutations(range(NU), L):
            for steps in itertools.product('ec', repeat=L - 1):
                if any(st == 'e' and not adjU(seq[i], seq[i+1]) for i, st in enumerate(steps)): continue
                rs = sorted(r[tuple(sorted((seq[i], seq[i+1])))] for i, st in enumerate(steps) if st == 'c')
                k = L + len(rs)
                if k > 7: continue
                s = min([rs[i] - (i + 1) for i in range(len(rs))], default=99)
                if s < 0: continue
                key = (seq[0], seq[-1], k)
                if s > UP.get(key, -1): UP[key] = s
    def bad_up(u, v, k, s): return k >= 1 and UP.get((u, v, k), -1) >= s

    degQ = [0] * q
    for a, b in cq: degQ[a] += 1; degQ[b] += 1
    PJ = {j: paths_k_q(q, cq, j) for j in range(2, min(q, 7) + 1)}
    def pj(a, b, j):
        if j == 1: return a == b
        return a != b and ((a, b) if a < b else (b, a)) in PJ.get(j, ())

    r1_forb = [[0] * q for _ in range(q)]
    for a in range(q):
        for b in range(q):
            mask = 0
            for j in range(1, min(q, 7) + 1):
                if not pj(a, b, j): continue
                for u in range(NU):
                    for v in range(NU):
                        if (u != v or 8 - j == 1) and bad_up(v, u, 8 - j, j):
                            mask |= (1 << (u * NU + v))
            r1_forb[a][b] = mask

    r2_forb = [[[0] * NU for _ in range(q)] for _ in range(NU)]
    for u in range(NU):
        for b in range(q):
            for v in range(NU):
                m_a = 0
                for a in range(q):
                    for j in range(1, min(q, 6) + 1):
                        if pj(a, b, j) and (u != v or 7 - j == 1) and bad_up(v, u, 7 - j, j + 1):
                            m_a |= (1 << a); break
                r2_forb[u][b][v] = m_a

    h7_adj = [0] * q
    if q >= 7:
        for a, b in PJ.get(7, ()): h7_adj[a] |= (1 << b); h7_adj[b] |= (1 << a)

    r3_conf = [[[0] * q for _ in range(NU)] for _ in range(NU)]
    for u in range(NU):
        for v in range(NU):
            for a in range(q):
                mb = 0
                for b in range(q):
                    for j in range(1, min(q, 5) + 1):
                        if pj(a, b, j) and (u != v or 6 - j == 1) and bad_up(v, u, 6 - j, j + 2):
                            mb |= (1 << b); break
                r3_conf[u][v][a] = mb

    order = sorted(range(q), key=lambda a: -degQ[a])
    cand_labs = []
    for a in range(q):
        cands = []
        self_f = r1_forb[a][a]
        for lm in range(1 << NU):
            if lm.bit_count() + degQ[a] > D: continue
            ok = True
            for u in range(NU):
                if not ((lm >> u) & 1): continue
                for v in range(NU):
                    if ((lm >> v) & 1) and ((self_f >> (u * NU + v)) & 1):
                        ok = False; break
                if not ok: break
            if ok: cands.append(lm)
        cand_labs.append(cands)

    def pair_ok(a, la, b, lb):
        f_ab = r1_forb[a][b]
        if not f_ab: return True
        for u in range(NU):
            if not ((la >> u) & 1): continue
            for v in range(NU):
                if ((lb >> v) & 1) and ((f_ab >> (u * NU + v)) & 1): return False
        return True

    lam = [0] * q; cnt = [0] * NU
    nodes = 0; leaves = 0; aborted = False

    def wcheck():
        nonlocal leaves
        leaves += 1
        free = sum(D - lam[b].bit_count() - degQ[b] for b in range(q))
        Ssets = [None] * NU
        for u in range(NU):
            nW = m[u] - cnt[u]
            if nW <= 0: continue
            E_unc = [(a, b) for a, b in cq if not ((lam[a] >> u) & 1) and not ((lam[b] >> u) & 1)]
            bmask = 0
            for b in range(q):
                lb = lam[b]
                for v in range(NU):
                    if (lb >> v) & 1: bmask |= r2_forb[u][b][v]
            for a, b in E_unc:
                if ((bmask >> a) & 1) and ((bmask >> b) & 1): return False
            allowed = ((1 << q) - 1) ^ bmask
            adm = []
            def find_cov(ei, cur, blk):
                if ei == len(E_unc):
                    for prev in adm:
                        if (prev & cur) == prev: return
                    adm[:] = [prev for prev in adm if (cur & prev) != cur]
                    adm.append(cur); return
                a, b = E_unc[ei]
                if ((cur >> a) & 1) or ((cur >> b) & 1):
                    find_cov(ei + 1, cur, blk); return
                if ((allowed >> a) & 1) and not ((blk >> a) & 1):
                    find_cov(ei + 1, cur | (1 << a), blk | h7_adj[a])
                if ((allowed >> b) & 1) and not ((blk >> b) & 1):
                    find_cov(ei + 1, cur | (1 << b), blk | h7_adj[b])
            find_cov(0, 0, 0)
            if not adm: return False
            mins = min(S.bit_count() for S in adm)
            if nW * mins > free: return False
            Ssets[u] = (nW, adm)
        for u in range(NU):
            if Ssets[u] is None: continue
            for v in range(u, NU):
                if Ssets[v] is None: continue
                if u == v and Ssets[u][0] < 2: continue
                if u != v and max(Ssets[u][0], Ssets[v][0]) < 2: continue
                ok_pair = False
                for S in Ssets[u][1]:
                    cm = 0; tmp = S
                    while tmp: lsb = tmp & -tmp; cm |= r3_conf[u][v][lsb.bit_length()-1]; tmp ^= lsb
                    for T in Ssets[v][1]:
                        if not (T & cm): ok_pair = True; break
                    if ok_pair: break
                if not ok_pair: return False
        return True

    def rec(i):
        nonlocal nodes, leaves, aborted
        nodes += 1
        if nodes > node_limit: aborted = True; return False
        if i == q: return wcheck()
        a = order[i]
        child_ok = 0
        for la in cand_labs[a]:
            over = False
            for u in range(NU):
                if ((la >> u) & 1) and cnt[u] + 1 > cap[u]: over = True; break
            if over: continue
            ok = True
            for pi in range(i):
                if not pair_ok(a, la, order[pi], lam[order[pi]]): ok = False; break
            if not ok: continue
            child_ok += 1
            lam[a] = la
            for u in range(NU):
                if (la >> u) & 1: cnt[u] += 1
            if rec(i + 1): return True
            for u in range(NU):
                if (la >> u) & 1: cnt[u] -= 1
            if aborted: return False
        if child_ok == 0: leaves += 1
        return False

    found = rec(0)
    if aborted: return "LIMIT", nodes, leaves
    return ("OPEN" if found else "CLOSED"), nodes, leaves

# === 1. (5,2) Lemma Q3 check (WITH ok_sdr properly included!) ===
print("=== 1. (5,2) Lemma-Q residues (e=8,9,10) with okQ + ok_sdr + Lemma Q3 ===")
cyc5 = []
for L in range(3, 6):
    for S in itertools.combinations(range(5), L):
        for p in itertools.permutations(S[1:]):
            if p[0] < p[-1]:
                c = (S[0],) + p
                cyc5.append((L, tuple((min(c[i], c[(i+1)%L]), max(c[i], c[(i+1)%L])) for i in range(L))))

for e in [8, 9, 10]:
    bad_before = 0; bad_after = 0; rem = []
    for gi, g in ATLAS[5]:
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        d = [g.degree(x) for x in range(5)]
        cap = [min(D, D - 4 + d[x]) for x in range(5)]
        need = 43 - (10 - len(F)) - e
        if sum(cap) < need: continue
        G = {x: [y for y in range(5) if y != x and (min(x,y), max(x,y)) not in F] for x in range(5)}
        fe_list = sorted({tuple(sorted(ed for ed in es if ed in F)) for L, es in cyc5 if L + sum(1 for ed in es if ed in F) == 8}, key=len)
        for n in itertools.product(*[range(c + 1) for c in cap]):
            if sum(n) != need: continue
            okQ = any(n[x] >= 3 and n[z] >= 3 for y in range(5) for x, z in itertools.combinations(G[y], 2))
            if okQ: continue
            okS = any(all(sorted(min(n[a], n[b]) for a, b in fe)[i] >= i + 3 for i in range(len(fe))) for fe in fe_list)
            if okS: continue
            bad_before += 1
            # Lemma Q3: F-triangle (x,y,z) with n[y] >= 7, n[x] >= 8, n[z] >= 8
            okQ3 = any(
                (min(x,y),max(x,y)) in F and (min(y,z),max(y,z)) in F and (min(x,z),max(x,z)) in F
                and n[y] >= 7 and n[x] >= 8 and n[z] >= 8
                for x, y, z in itertools.permutations(range(5), 3)
            )
            if not okQ3:
                bad_after += 1; rem.append((gi, sorted(F), n))
    print(f"  (5,2) e={e:2d}: after okQ+okS = {bad_before:2d} -> after Lemma Q3 = {bad_after:2d} {rem[:3]}")

# === 2. Cell (4,3): Exact Mreq(E) and 60-vector random Aut(F)-orbit sample with node_limit=200000 ===
print("\n=== 2. Cell (4,3): Exact Mreq(E) & 60-vector random orbit sample (node_limit=200k) ===")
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

all_orbits_43 = collections.defaultdict(list)
for e in range(10, 18):
    by_F = collections.defaultdict(list)
    mreq = 99
    for gi, g in ATLAS[4]:
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        dF = [g.degree(x) for x in range(4)]
        cap = [min(D, D - 3 + dF[x]) for x in range(4)]
        need = 43 - (6 - len(F)) - e
        if sum(cap) < need: continue
        # Aut(F)
        auts = [p for p in itertools.permutations(range(4)) if all(g.has_edge(p[a], p[b]) == g.has_edge(a, b) for a, b in itertools.combinations(range(4), 2))]
        seen_orb = set()
        for m in itertools.product(*[range(c+1) for c in cap]):
            if sum(m) == need and not ext4_ok(F, m, cap):
                mreq = min(mreq, max(m))
                canon = min(tuple(m[p[i]] for i in range(4)) for p in auts)
                if canon not in seen_orb:
                    seen_orb.add(canon)
                    by_F[gi].append((F, canon))
    print(f"  Exact Mreq(E={e:2d}) = {mreq} | ext4 orbit-vecs across F = {sum(len(v) for v in by_F.values())}")
    for name, q, cq, shape in Qs43:
        if len(cq) != e: continue
        A, pok = qh_analyse_q(q, cq)
        for gi, vecs in by_F.items():
            if (not pok) and all(max(m) > A for _, m in vecs): continue
            for F, m in vecs:
                all_orbits_43[e].append((name, q, cq, shape, gi, F, m))

rng = random.Random(42)
est_total_nodes = 0
est_total_leaves = 0
for e in range(10, 17):
    pool = all_orbits_43[e]
    samp = rng.sample(pool, min(12, len(pool)))
    cl = op = lim = 0; nds = []; lvs = []
    open_examples = []
    for name, q, cq, shape, gi, F, m in samp:
        st, nd, lv = genU_check(4, F, m, q, cq, node_limit=200000)
        nds.append(nd); lvs.append(lv)
        if st == "CLOSED": cl += 1
        elif st == "OPEN": op += 1; open_examples.append((name, shape, gi, m))
        else: lim += 1
    avg_n = sum(nds)/len(nds); avg_l = sum(lvs)/len(lvs)
    est_total_nodes += avg_n * len(pool)
    est_total_leaves += avg_l * len(pool)
    print(f"  e={e:2d} (n_orb={len(pool):4d}, samp={len(samp):2d}): CL={cl:2d} OP={op:2d} LIM={lim:2d} | avg_nd={avg_n:8.1f} max_nd={max(nds):6d} avg_lv={avg_l:7.1f} {open_examples[:2]}", flush=True)
print(f"  ESTIMATED TOTAL (4,3) orbit-reduced: nodes ~ {est_total_nodes:,.0f}, leaves ~ {est_total_leaves:,.0f} (raw 2.1x higher!)")

# === 3. Cell (3,4): genU(NU=3) on 8v survivors (18), 9v survivors (sample 20 3-hub + 20 non-3-hub), [2,2] (4), [2,1,1] (1) ===
print("\n=== 3. Cell (3,4): genU(NU=3) closure probe on survivors ===")
def test_34_graph(name, g):
    e = g.number_of_edges(); q = g.number_of_nodes()
    nodes = list(g.nodes()); idx = {v: i for i, v in enumerate(nodes)}
    cq = [(idx[u], idx[v]) for u, v in g.edges()]
    # Test every bad (F, m) for u=3 at this e
    worst_st = "CLOSED"; tot_nd = 0; bad_vecs = 0
    for gi, fg in ATLAS[3]:
        F = {(min(a,b), max(a,b)) for a, b in fg.edges()}
        dF = [fg.degree(x) for x in range(3)]
        cap = [min(D, D - 2 + dF[x]) for x in range(3)]
        need = 43 - (3 - len(F)) - e
        if sum(cap) < need: continue
        # Deduplicate under Aut(F)
        auts = [p for p in itertools.permutations(range(3)) if all(fg.has_edge(p[a], p[b]) == fg.has_edge(a, b) for a, b in itertools.combinations(range(3), 2))]
        orbs = set()
        for m in itertools.product(*[range(c+1) for c in cap]):
            if sum(m) == need:
                orbs.add(min(tuple(m[p[i]] for i in range(3)) for p in auts))
        for m in orbs:
            bad_vecs += 1
            st, nd, _ = genU_check(3, F, m, q, cq, node_limit=50000)
            tot_nd += nd
            if st == "OPEN": worst_st = "OPEN"; return worst_st, tot_nd, bad_vecs, (gi, m)
            if st == "LIMIT" and worst_st == "CLOSED": worst_st = "LIMIT"
    return worst_st, tot_nd, bad_vecs, None

# Test 8v survivors (all 18)
cl8 = op8 = lim8 = nd8 = 0
for e in [18, 17, 16]:
    gs = load_g6(f"/tmp/k4d9/d7_n8_e{e}.g6")
    min_need = 43 - min(3, e - 16) - e
    for idx_g, g in enumerate(gs):
        A, pok = qh_analyse_q(8, list(g.edges()))
        if (not pok) and 3*A < min_need: continue
        st, nd, bv, ex = test_34_graph(f"8v_{e}_{idx_g}", g)
        nd8 += nd
        if st == "CLOSED": cl8 += 1
        elif st == "OPEN": op8 += 1; print(f"    8v OPEN: e={e} #{idx_g} degs={sorted(d for _,d in g.degree())} ex={ex}")
        else: lim8 += 1
print(f"  (3,4) 8v survivors (18): CLOSED={cl8}, OPEN={op8}, LIMIT={lim8} (total nodes={nd8})")

# Test 9v survivors (sample 15 3-hub + 15 non-3-hub from e=16..21)
hubs9 = []; nonhubs9 = []
for e in [21, 20, 19, 18, 17, 16]:
    gs = load_g6(f"/tmp/k4d9/d7_n9_e{e}.g6")
    min_need = 43 - min(3, e - 16) - e
    for g in gs:
        A, pok = qh_analyse_q(9, list(g.edges()))
        if (not pok) and 3*A < min_need: continue
        is_vc3 = any(all(u in H or v in H for u, v in g.edges()) for H in itertools.combinations(g.nodes(), 3))
        if is_vc3: hubs9.append((e, g))
        else: nonhubs9.append((e, g))

for label, pool in [("9v 3-hub", hubs9), ("9v non-3-hub", nonhubs9)]:
    samp = rng.sample(pool, min(15, len(pool)))
    cl = op = lim = tot_n = 0; op_ex = []
    for e, g in samp:
        st, nd, bv, ex = test_34_graph(label, g)
        tot_n += nd
        if st == "CLOSED": cl += 1
        elif st == "OPEN": op += 1; op_ex.append((e, sorted((d for _,d in g.degree()), reverse=True), ex))
        else: lim += 1
    print(f"  (3,4) {label:12s} (samp {len(samp)}/{len(pool)}): CLOSED={cl}, OPEN={op}, LIMIT={lim}, total_nodes={tot_n} {op_ex[:2]}", flush=True)

# Test [2,1,1] K5+K3+K3 (e=16, 11v)
K5_K3_K3 = nx.disjoint_union(nx.disjoint_union(nx.complete_graph(5), nx.complete_graph(3)), nx.complete_graph(3))
st, nd, bv, ex = test_34_graph("K5+K3+K3", K5_K3_K3)
print(f"  (3,4)[2,1,1] K5+K3+K3 (11v, e=16): genU(NU=3) -> {st} (nodes={nd}, ex={ex})")

# === 4. Cell (1,6) 7+7 and 8+6 cut-splits WITH deg(s) <= 9 ===
print("\n=== 4. Cell (1,6) exact cut-splits 7+7 and 8+6 WITH deg(s) <= 9 ===")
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
# For 7+7 (e=17+17=34): deg_A(s) + deg_B(s) <= 9, each <= 6. Since each side is a 7v graph with e=17,
# enumerate all (g1, v1) and (g2, v2) with e=17 and deg(v1)+deg(v2) <= 9!
k7m4 = [g for g in CONN[7] if g.number_of_edges() == 17]
tot77 = kill77 = 0
for i in range(len(k7m4)):
    for j in range(i, len(k7m4)):
        g1, g2 = k7m4[i], k7m4[j]
        for v1 in g1.nodes():
            for v2 in g2.nodes():
                if g1.degree(v1) + g2.degree(v2) > 9: continue
                tot77 += 1
                h1 = g1.copy(); h1.remove_node(v1)
                h2 = g2.copy(); h2.remove_node(v2)
                if pair_cross_kills(h1, h2): kill77 += 1
print(f"  (1,6) 7+7 cut-splits with deg(s)<=9: {kill77}/{tot77} killed by SC-cut!")

g8_19 = load_g6("/tmp/k4d9/d7_n8_e19.g6")
K5 = nx.complete_graph(5)
tot86 = kill86 = 0
for g1 in g8_19:
    for v1 in g1.nodes():
        if g1.degree(v1) + 5 > 9: continue
        tot86 += 1
        h1 = g1.copy(); h1.remove_node(v1)
        if pair_cross_kills(h1, K5): kill86 += 1
print(f"  (1,6) 8+6 cut-splits with deg(s)<=9: {kill86}/{tot86} killed by SC-cut!")
