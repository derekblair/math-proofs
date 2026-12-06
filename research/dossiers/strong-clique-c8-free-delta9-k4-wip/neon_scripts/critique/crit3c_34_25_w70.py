# Neon critique of a plan, not a proof; native review pending
"""Section (3) remaining exact measurements:
  1. COMPLETE (3,4) genU(NU=3) + early-R2 sweep of ALL 216 9v + 18 8v + 40 [3,1] + 4 [2,2] survivors
     (plan only sampled 30/216 of 9v and tested 0/44 of [3,1]/[2,2]!).
  2. Exact (4,3) module-count breakdown (after removing the 3 SC-cut-killed 5+3 Qs) + verify 1-line per-vertex-cap fix on K_{2,5}.
  3. Exact (2,5)+(1,6) 9v->10v->11v degree-<=3 attachment counts & 2,589 9v-survivor iso-class/dense breakdown.
  4. Compare (7,0) w70d and (6,1) w6d box/F-class volume at Delta=10 vs Delta=9.
"""

import itertools
import math
import time
from collections import defaultdict, Counter
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

D = 9
NEED = 43
T0 = time.time()

# --- Helpers for genU(NU=3) with exact K4D10G semantics + early-R2 ---
def paths_k_q(q, cq, k):
    adj = [0] * q
    for a, b in cq: adj[a] |= 1 << b; adj[b] |= 1 << a
    out = set()
    for s in range(q):
        st = [(s, 1 << s, 1)]
        while st:
            x, mk, d = st.pop()
            if d == k:
                if s < x: out.add((s, x))
                continue
            rem = adj[x] & ~mk
            while rem:
                lsb = rem & -rem; y = lsb.bit_length() - 1; rem ^= lsb
                st.append((y, mk | lsb, d + 1))
    return out

def bounds_U3(F, m, cap):
    c = {e: max(0, min(m[e[0]], m[e[1]]) - 2) for e in F}
    r = {}
    for x, y in itertools.combinations(range(3), 2):
        best = c.get((x, y), 0)
        v = 3 - x - y
        k1 = (x, v) if x < v else (v, x)
        k2 = (y, v) if y < v else (v, y)
        if k1 in c and k2 in c:
            best = max(best, c[k1] + c[k2] - cap[v])
        r[(x, y)] = best
    return r

def compute_up3(F, m, cap):
    r = bounds_U3(F, m, cap)
    adjU = lambda a, b: ((a, b) if a < b else (b, a)) not in F
    UP = {}
    for L in range(1, 4):
        for seq in itertools.permutations(range(3), L):
            for steps in itertools.product('ec', repeat=L - 1):
                if any(st == 'e' and not adjU(seq[i], seq[i+1]) for i, st in enumerate(steps)): continue
                rs = sorted(r[(seq[i], seq[i+1]) if seq[i] < seq[i+1] else (seq[i+1], seq[i])]
                            for i, st in enumerate(steps) if st == 'c')
                k = L + len(rs)
                if k > 7: continue
                s = min([rs[i] - (i + 1) for i in range(len(rs))], default=99)
                if s < 0: continue
                key = (seq[0], seq[-1], k)
                if s > UP.get(key, -1): UP[key] = s
    return UP

# Precompute u=3 Aut(F)-orbits for e = 16..22
atlas3 = [(gi, g) for gi, g in enumerate(graph_atlas_g()) if g.number_of_nodes() == 3]
u3_orbs_by_e = {}
up3_cache = {}
for e in range(16, 23):
    d = {}
    for gi, g in atlas3:
        F = frozenset((min(a,b), max(a,b)) for a, b in g.edges())
        dF = [g.degree(x) for x in range(3)]
        cap = tuple(min(D, D - 2 + dF[x]) for x in range(3))
        need = NEED - (3 - len(F)) - e
        raw = [m for m in itertools.product(*(range(cap[i] + 1) for i in range(3))) if sum(m) == need]
        if not raw: continue
        auts = list(nx.algorithms.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
        orbs = sorted({min(tuple(m[p[i]] for i in range(3)) for p in auts) for m in raw})
        d[gi] = (F, cap, orbs, len(raw))
        for m in orbs:
            if (F, m) not in up3_cache:
                up3_cache[(F, m)] = compute_up3(F, m, cap)
    u3_orbs_by_e[e] = d

def precompute_q3(q, cq):
    adj = [0] * q; degQ = [0] * q
    for a, b in cq:
        adj[a] |= 1 << b; adj[b] |= 1 << a
        degQ[a] += 1; degQ[b] += 1
    ptab = [[0] * q for _ in range(q)]
    for s in range(q):
        ptab[s][s] |= 1 << 1
        st = [(s, 1 << s, 1)]
        while st:
            x, mk, d = st.pop()
            if d > 1: ptab[s][x] |= 1 << d
            if d == 7: continue
            rem = adj[x] & ~mk
            while rem:
                lsb = rem & -rem; y = lsb.bit_length() - 1; rem ^= lsb
                st.append((y, mk | lsb, d + 1))
    h7_adj = [0] * q
    for a in range(q):
        for b in range(q):
            if a != b and ((ptab[a][b] >> 7) & 1): h7_adj[a] |= 1 << b
    order = sorted(range(q), key=lambda a: -degQ[a])
    edges_up_to = [[] for _ in range(q + 1)]
    for i in range(1, q + 1):
        dec = set(order[:i])
        edges_up_to[i] = [(a, b) for a, b in cq if a in dec and b in dec]
    cand_labs = [[la for la in range(8) if la.bit_count() + degQ[a] <= D] for a in range(q)]
    return degQ, ptab, h7_adj, order, edges_up_to, cand_labs

def solve_u3(q, cq, qinfo, F, cap, m, UP, node_limit=150000):
    degQ, ptab, h7_adj, order, edges_up_to, cand_labs = qinfo
    def bad_up(u, v, k, s): return k >= 1 and UP.get((u, v, k), -1) >= s
    r1_forb = [[0] * q for _ in range(q)]
    for a in range(q):
        for b in range(q):
            pm = ptab[a][b]; fm = 0
            for j in range(1, min(q, 7) + 1):
                if not ((pm >> j) & 1): continue
                if j == 1 and a != b: continue
                if j > 1 and a == b: continue
                for u in range(3):
                    for v in range(3):
                        if (u != v or 8 - j == 1) and bad_up(v, u, 8 - j, j):
                            fm |= 1 << (u * 3 + v)
            r1_forb[a][b] = fm
    self_mask = [0] * q
    for a in range(q):
        fm = r1_forb[a][a]; mk = 0
        for la in cand_labs[a]:
            if not any(((la>>u)&1) and ((la>>v)&1) and ((fm>>(u*3+v))&1) for u in range(3) for v in range(3)):
                mk |= 1 << la
        self_mask[a] = mk
    ok_pair = [[None] * q for _ in range(q)]
    for i in range(q):
        a = order[i]
        for j in range(i + 1, q):
            b = order[j]; fm = r1_forb[a][b]; tbl = [0] * 8; sm_b = self_mask[b]
            for la in range(8):
                if not ((self_mask[a] >> la) & 1): continue
                forb_v = 0
                for u in range(3):
                    if (la >> u) & 1: forb_v |= (fm >> (u * 3)) & 7
                if forb_v == 0: tbl[la] = sm_b
                else:
                    rm = 0
                    for lb in range(8):
                        if ((sm_b >> lb) & 1) and not (lb & forb_v): rm |= 1 << lb
                    tbl[la] = rm
            ok_pair[i][j] = tbl
    r2_forb_la = [[[0] * 8 for _ in range(q)] for _ in range(3)]
    for u in range(3):
        for b in range(q):
            per_v = [0] * 3
            for v in range(3):
                ma = 0
                for a in range(q):
                    pm = ptab[a][b]
                    for j in range(1, min(q, 6) + 1):
                        if not ((pm >> j) & 1): continue
                        if j == 1 and a != b: continue
                        if j > 1 and a == b: continue
                        if (u != v or 7 - j == 1) and bad_up(v, u, 7 - j, j + 1):
                            ma |= 1 << a; break
                per_v[v] = ma
            for la in range(8):
                cm = 0
                for v in range(3):
                    if (la >> v) & 1: cm |= per_v[v]
                r2_forb_la[u][b][la] = cm
    r3_conf = [[[0] * q for _ in range(3)] for _ in range(3)]
    for u in range(3):
        for v in range(3):
            for a in range(q):
                mb = 0
                for b in range(q):
                    pm = ptab[a][b]
                    for j in range(1, min(q, 5) + 1):
                        if not ((pm >> j) & 1): continue
                        if j == 1 and a != b: continue
                        if j > 1 and a == b: continue
                        if (u != v or 6 - j == 1) and bad_up(v, u, 6 - j, j + 2):
                            mb |= 1 << b; break
                r3_conf[u][v][a] = mb

    lam = [0] * q; cnt = [0, 0, 0]
    nodes = er2 = lr2 = fl = 0; aborted = False
    all_q = (1 << q) - 1
    avail = [self_mask[order[i]] for i in range(q)]

    def wcheck(b0, b1, b2):
        nonlocal lr2, fl
        bms = (b0, b1, b2)
        for u in range(3):
            if m[u] > cnt[u]:
                bm = bms[u]
                for a, b in cq:
                    if not ((lam[a] >> u) & 1) and not ((lam[b] >> u) & 1):
                        if ((bm >> a) & 1) and ((bm >> b) & 1):
                            lr2 += 1; return False
        fl += 1
        free = sum(D - lam[b].bit_count() - degQ[b] for b in range(q))
        Ssets = [None] * 3
        for u in range(3):
            nW = m[u] - cnt[u]
            if nW <= 0: continue
            E_unc = [(a, b) for a, b in cq if not ((lam[a] >> u) & 1) and not ((lam[b] >> u) & 1)]
            allowed = all_q ^ bms[u]
            adm = []
            def fc(ei, cur, blk):
                if ei == len(E_unc):
                    if not any((p & cur) == p for p in adm):
                        adm[:] = [p for p in adm if (cur & p) != cur]
                        adm.append(cur)
                    return
                a, b = E_unc[ei]
                if ((cur >> a) & 1) or ((cur >> b) & 1): fc(ei + 1, cur, blk); return
                if ((allowed >> a) & 1) and not ((blk >> a) & 1): fc(ei + 1, cur | (1 << a), blk | h7_adj[a])
                if ((allowed >> b) & 1) and not ((blk >> b) & 1): fc(ei + 1, cur | (1 << b), blk | h7_adj[b])
            fc(0, 0, 0)
            if not adm or nW * min(S.bit_count() for S in adm) > free: return False
            Ssets[u] = (nW, adm)
        for u in range(3):
            if Ssets[u] is None: continue
            for v in range(u, 3):
                if Ssets[v] is None: continue
                if u == v and Ssets[u][0] < 2: continue
                if u != v and max(Ssets[u][0], Ssets[v][0]) < 2: continue
                ok_p = False; rc_uv = r3_conf[u][v]
                for S in Ssets[u][1]:
                    cm = 0; tmp = S
                    while tmp: lsb = tmp & -tmp; cm |= rc_uv[lsb.bit_length() - 1]; tmp ^= lsb
                    for T in Ssets[v][1]:
                        if not (T & cm): ok_p = True; break
                    if ok_p: break
                if not ok_p: return False
        return True

    def rec(i, b0, b1, b2):
        nonlocal nodes, er2, aborted
        nodes += 1
        if nodes > node_limit: aborted = True; return False
        if i == q: return wcheck(b0, b1, b2)
        if i > 0:
            rem_q = q - i; e_sub = edges_up_to[i]
            if e_sub:
                bms = (b0, b1, b2)
                for u in range(3):
                    if m[u] > cnt[u] + rem_q:
                        bm = bms[u]
                        for a, b in e_sub:
                            if not ((lam[a] >> u) & 1) and not ((lam[b] >> u) & 1):
                                if ((bm >> a) & 1) and ((bm >> b) & 1):
                                    er2 += 1; return False
        a = order[i]; am = avail[i]
        if not am: return False
        saved = avail[i + 1:]
        r2_0 = r2_forb_la[0][a]; r2_1 = r2_forb_la[1][a]; r2_2 = r2_forb_la[2][a]
        op_i = ok_pair[i]
        c0, c1, c2 = cnt[0], cnt[1], cnt[2]
        cap0, cap1, cap2 = cap[0], cap[1], cap[2]
        while am:
            lsb = am & -am; la = lsb.bit_length() - 1; am ^= lsb
            n0 = c0 + (la & 1); n1 = c1 + ((la >> 1) & 1); n2 = c2 + ((la >> 2) & 1)
            if n0 > cap0 or n1 > cap1 or n2 > cap2: continue
            lam[a] = la; cnt[0] = n0; cnt[1] = n1; cnt[2] = n2
            for j in range(i + 1, q): avail[j] = saved[j - i - 1] & op_i[j][la]
            if rec(i + 1, b0 | r2_0[la], b1 | r2_1[la], b2 | r2_2[la]): return True
            if aborted: return False
        cnt[0], cnt[1], cnt[2] = c0, c1, c2
        avail[i + 1:] = saved
        return False

    found = rec(0, 0, 0, 0)
    return ("LIMIT" if aborted else ("OPEN" if found else "CLOSED")), nodes, er2, lr2, fl

def qh_34(q, cq, e):
    """Exact QH for (3,4): if not has_adm and 6*A + 2*e <= 78 => closed!"""
    P7 = paths_k_q(q, cq, 7); P6 = paths_k_q(q, cq, 6)
    p7 = [0]*q; p6 = [0]*q
    for a, b in P7: p7[a] |= 1<<b; p7[b] |= 1<<a
    for a, b in P6: p6[a] |= 1<<b; p6[b] |= 1<<a
    free = []
    def ef(v, cur, blk):
        free.append(cur)
        for u in range(v, q):
            if not ((blk>>u)&1): ef(u+1, cur|(1<<u), blk|p7[u])
    ef(0, 0, 0)
    A = max(x.bit_count() for x in free)
    if 6 * A + 2 * e > 78: return False
    p6_of = []
    for S in free:
        nb = 0; tmp = S
        while tmp: lsb = tmp & -tmp; nb |= p6[lsb.bit_length()-1]; tmp ^= lsb
        p6_of.append(nb)
    for i, S in enumerate(free):
        nbS = p6_of[i]
        for j in range(i, len(free)):
            if not (free[j] & nbS) and all((((S|free[j])>>a)&1) or (((S|free[j])>>b)&1) for a, b in cq):
                return False
    return True

def sc_cut_pair(g1, g2):
    def has_p(adj, u, v, L):
        st = [(u, 1<<u, 0)]
        while st:
            x, mk, d = st.pop()
            if d == L - 1:
                if v in adj[x] and not ((mk>>v)&1): return True
                continue
            for y in adj[x]:
                if y != v and not ((mk>>y)&1): st.append((y, mk|(1<<y), d+1))
        return False
    def min_vc(g):
        n = g.number_of_nodes(); es = list(g.edges())
        if not es: return 0
        for k in range(1, n+1):
            for S in itertools.combinations(range(n), k):
                Ss = set(S)
                if all(a in Ss or b in Ss for a, b in es): return k
        return n
    g1 = nx.convert_node_labels_to_integers(g1); g2 = nx.convert_node_labels_to_integers(g2)
    if min_vc(g1) < 2 or min_vc(g2) < 2: return False
    a1 = [list(g1.neighbors(i)) for i in range(g1.number_of_nodes())]
    a2 = [list(g2.neighbors(i)) for i in range(g2.number_of_nodes())]
    ni1 = [v for v in range(len(a1)) if a1[v]]; ni2 = [v for v in range(len(a2)) if a2[v]]
    pl1 = {(a,b): {j for j in (1,2,3,4,5) if has_p(a1,a,b,j)} for a,b in itertools.combinations(ni1,2)}
    pl2 = {(a,b): {j for j in (1,2,3,4,5) if has_p(a2,a,b,j)} for a,b in itertools.combinations(ni2,2)}
    for s1 in pl1.values():
        for s2 in pl2.values():
            if not any((6 - j) in s2 for j in s1): return False
    return True

print("=== 1. COMPLETE (3,4) genU(NU=3) + early-R2 SWEEP ON ALL SURVIVORS ===", flush=True)
def load_g6(p):
    return [nx.from_graph6_bytes(l.strip().encode()) for l in open(p) if l.strip() and not l.startswith("#")]

# Collect all 4 survivor families: 9v, 8v, [3,1], [2,2]
fams = {}
# 9v
s9 = []
for e in range(16, 23):
    for g in load_g6(f"/tmp/k4d9/d7_n9_e{e}.g6"):
        cq = tuple(sorted((min(a,b), max(a,b)) for a, b in g.edges()))
        if not qh_34(9, cq, e): s9.append((9, cq, e))
fams["9v"] = s9
# 8v
s8 = []
for e in range(16, 20):
    for g in load_g6(f"/tmp/k4d9/d7_n8_e{e}.g6"):
        cq = tuple(sorted((min(a,b), max(a,b)) for a, b in g.edges()))
        if not qh_34(8, cq, e): s8.append((8, cq, e))
fams["8v"] = s8
# [3,1] (7v + 3v) and [2,2] (5v + 5v)
conn = defaultdict(list)
for g in graph_atlas_g():
    n = g.number_of_nodes()
    if n in (3, 5, 7) and nx.is_connected(g): conn[n].append(g)
s31 = []
for g7 in conn[7]:
    if g7.number_of_edges() > 17: continue
    for g3 in conn[3]:
        e = g7.number_of_edges() + g3.number_of_edges()
        if e < 16: continue
        if sc_cut_pair(g7, g3): continue
        cq = tuple(sorted((min(a,b), max(a,b)) for a, b in g7.edges()) + sorted((7+min(a,b), 7+max(a,b)) for a, b in g3.edges()))
        if not qh_34(10, cq, e): s31.append((10, cq, e))
fams["[3,1]"] = s31
s22 = []
c5 = conn[5]
for i in range(len(c5)):
    for j in range(i, len(c5)):
        e = c5[i].number_of_edges() + c5[j].number_of_edges()
        if e < 16: continue
        if sc_cut_pair(c5[i], c5[j]): continue
        cq = tuple(sorted((min(a,b), max(a,b)) for a, b in c5[i].edges()) + sorted((5+min(a,b), 5+max(a,b)) for a, b in c5[j].edges()))
        if not qh_34(10, cq, e): s22.append((10, cq, e))
fams["[2,2]"] = s22

for fname, qlist in fams.items():
    t1 = time.time()
    n_vecs = n_cl = n_op = n_lim = 0
    tot_nd = tot_er2 = tot_lr2 = tot_fl = max_lv = 0
    open_ex = []
    for q, cq, e in qlist:
        qi = precompute_q3(q, cq)
        for gi, (F, cap, orbs, _) in u3_orbs_by_e[e].items():
            for m in orbs:
                n_vecs += 1
                st, nd, er2, lr2, fl = solve_u3(q, cq, qi, F, cap, m, up3_cache[(F, m)])
                if st == "CLOSED": n_cl += 1
                elif st == "OPEN":
                    n_op += 1
                    if len(open_ex) < 5: open_ex.append((q, e, gi, m, cq[:6]))
                else: n_lim += 1
                tot_nd += nd; tot_er2 += er2; tot_lr2 += lr2; tot_fl += fl
                if er2 + lr2 + fl > max_lv: max_lv = er2 + lr2 + fl
    print(f"  {fname:5s}: {len(qlist):3d} surv Qs, {n_vecs:4d} orb vecs | CL={n_cl:4d} OPEN={n_op:2d} LIM={n_lim:2d} | nodes={tot_nd:8d}, leaves={tot_er2+tot_lr2+tot_fl:7d} (er2={tot_er2}, lr2={tot_lr2}, full={tot_fl}), max_lv={max_lv} ({time.time()-t1:.1f}s)", flush=True)
    if open_ex: print(f"        OPEN examples: {open_ex}", flush=True)

# ==============================================================================
# 2. (2,5)+(1,6) 9v->10v->11v DEGREE-<=3 ATTACHMENT SIZE ESTIMATE
# ==============================================================================
print("\n=== 2. (2,5)+(1,6) 9v->10v->11v DEGREE-<=3 EXTENSION COUNTS ===", flush=True)
# Count 9v e=19..22 and 10v e=22..25 connected dense-free graphs -> exact # of degree <= 3 attachments!
ext_9_to_10 = 0
for e9 in (19, 20, 21, 22):
    cnt = len(load_g6(f"/tmp/k4d9/d7_n9_e{e9}.g6"))
    # need e9 + d >= 22 and d <= 3 => d in [max(0, 22-e9) .. 3]
    ways = sum(math.comb(9, d) for d in range(max(1, 22 - e9), 4))
    ext_9_to_10 += cnt * ways
    print(f"  9v e={e9}: {cnt:3d} iso graphs x {ways:3d} deg-<=3 attachments (to reach e>=22) = {cnt*ways:6d}")
print(f"  TOTAL 9v->10v (e>=22) degree-<=3 attachment checks: {ext_9_to_10}")

# 10v e=22..25 from test_early_r2.py counts: 266, 67, 8, 2
n10_cnts = {22: 266, 23: 67, 24: 8, 25: 2}
ext_10_to_11 = 0
for e10, cnt in n10_cnts.items():
    ways = sum(math.comb(10, d) for d in range(max(1, 25 - e10), 4))
    ext_10_to_11 += cnt * ways
    print(f"  10v e={e10}: {cnt:3d} iso graphs x {ways:3d} deg-<=3 attachments (to reach e>=25) = {cnt*ways:6d}")
print(f"  TOTAL 10v->11v (e>=25) degree-<=3 attachment checks: {ext_10_to_11}")

# ==============================================================================
# 3. (7,0) w70d AND (6,1) w6d BOX VOLUME: DELTA=10 vs DELTA=9
# ==============================================================================
print("\n=== 3. (7,0) w70d & (6,1) w6d BOX VOLUME: DELTA=10 vs DELTA=9 ===", flush=True)
for u, eout, name in [(7, 0, "(7,0)"), (6, 0, "(6,0)"), (6, 1, "(6,1) e=1..3")]:
    gs = [g for g in graph_atlas_g() if g.number_of_nodes() == u]
    for Dval in (10, 9):
        need_base = 7 * (Dval - 3) + 1
        eouts = [1, 2, 3] if name.startswith("(6,1)") else [eout]
        tot_f = 0; tot_box = 0
        for eo in eouts:
            for g in gs:
                if u == 7 and eo == 0 and g.number_of_edges() == 0: continue
                eF = g.number_of_edges()
                cap = [min(Dval, Dval - (u - 1) + g.degree(x)) for x in range(u)]
                need = need_base - (u * (u - 1) // 2 - eF) - eo
                if sum(cap) < need: continue
                tot_f += 1
                # exact count of integer tuples 0 <= m_i <= cap_i with sum m_i == need (DP!)
                dp = [0] * (max(0, need) + 1)
                dp[0] = 1
                for c in cap:
                    ndp = [0] * len(dp)
                    for s in range(len(dp)):
                        if dp[s]:
                            for v in range(min(c, len(dp) - 1 - s) + 1):
                                ndp[s + v] += dp[s]
                    dp = ndp
                tot_box += dp[max(0, need)]
        print(f"  {name:12s} D={Dval:2d}: active F-classes={tot_f:4d}, total boundary box vectors={tot_box:9d}")
