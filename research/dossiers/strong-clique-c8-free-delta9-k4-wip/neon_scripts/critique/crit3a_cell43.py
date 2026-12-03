# Neon critique of a plan, not a proof; native review pending
"""Section (3) independent EXACT full sweep of ALL 4,888 (4,3) Aut(F)-orbit vectors at Delta=9
matching K4D10G.Check / test_early_r2.py semantics EXACTLY (exact connector slack s >= j / j+1 / j+2)
with fast bitmask forward-intersection and K4D10G.Cert-faithful leaf breakdown:
  early_cap, early_r2, leaf_r2, full_wcheck, OPEN, LIMIT.
"""

import itertools
import time
from collections import defaultdict
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

D = 9
NEED = 43
NU = 4
T_START = time.time()
SOFT_BUDGET = 420.0

atlas4 = [(gi, g) for gi, g in enumerate(graph_atlas_g()) if g.number_of_nodes() == 4]

cyc4 = []
for L in range(3, 5):
    for S in itertools.combinations(range(4), L):
        for p in itertools.permutations(S[1:]):
            if p[0] < p[-1]:
                c = (S[0],) + p
                cyc4.append((L, tuple((min(c[i], c[(i+1)%L]), max(c[i], c[(i+1)%L])) for i in range(L))))

def bounds_U(F, m, cap):
    c = {e: max(0, min(m[e[0]], m[e[1]]) - 2) for e in F}
    r = {}
    for x, y in itertools.combinations(range(4), 2):
        best = c.get((x, y), 0)
        for v in range(4):
            if v == x or v == y: continue
            k1 = (x, v) if x < v else (v, x)
            k2 = (y, v) if y < v else (v, y)
            if k1 in c and k2 in c:
                val = c[k1] + c[k2] - cap[v]
                if val > best: best = val
        r[(x, y)] = best
    return r

def ext4_ok(F, m, cap):
    r = bounds_U(F, m, cap)
    for L, es in cyc4:
        nc = 8 - L
        if nc < 0 or nc > L: continue
        fe = [e for e in es if e in F]; ge = [e for e in es if e not in F]
        ex = nc - len(fe)
        if ex < 0 or ex > len(ge): continue
        rs = sorted([r[e] for e in fe] + (sorted((r[e] for e in ge), reverse=True)[:ex] if ex else []))
        if all(rs[i] >= i + 1 for i in range(nc)): return True
    return False

def get_ext4_orbits(eout):
    res = {}
    for gi, g in atlas4:
        F = frozenset((min(a,b), max(a,b)) for a, b in g.edges())
        dF = [g.degree(x) for x in range(4)]
        cap = tuple(min(D, D - 3 + dF[x]) for x in range(4))
        need = NEED - (6 - len(F)) - eout
        if sum(cap) < need: continue
        fe_set = set()
        for L, es in cyc4:
            if L < 4: continue
            fe = tuple(sorted(e for e in es if e in F))
            if L + len(fe) == 8: fe_set.add(fe)
        fe_list = sorted(fe_set, key=len)
        raw = []
        for m in itertools.product(*(range(cap[i] + 1) for i in range(4))):
            if sum(m) != need: continue
            if any(all(rs[i] >= i + 3 for i in range(len(fe)))
                   for fe in fe_list for rs in [sorted(min(m[a], m[b]) for a, b in fe)]):
                continue
            if ext4_ok(F, m, cap): continue
            raw.append(m)
        if not raw: continue
        auts = list(nx.algorithms.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
        orbs = sorted({min(tuple(m[p[i]] for i in range(4)) for p in auts) for m in raw})
        res[gi] = (F, cap, orbs, len(raw))
    return res

def compute_up_table(F, m, cap):
    """Exact UP[(u, v, k)] = max slack s (matching K4D10G.Check.upTab & test_early_r2.py:60-72)."""
    r = bounds_U(F, m, cap)
    adjU = lambda a, b: ((a, b) if a < b else (b, a)) not in F
    UP = {}
    for L in range(1, 5):
        for seq in itertools.permutations(range(4), L):
            for steps in itertools.product('ec', repeat=L - 1):
                if any(st == 'e' and not adjU(seq[i], seq[i+1]) for i, st in enumerate(steps)):
                    continue
                rs = sorted(r[(seq[i], seq[i+1]) if seq[i] < seq[i+1] else (seq[i+1], seq[i])]
                            for i, st in enumerate(steps) if st == 'c')
                k = L + len(rs)
                if k > 7: continue
                s = min([rs[i] - (i + 1) for i in range(len(rs))], default=99)
                if s < 0: continue
                key = (seq[0], seq[-1], k)
                if s > UP.get(key, -1): UP[key] = s
    return UP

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

def qh_analyse_q(q, cq):
    if q < 7: return q, True
    P7 = paths_k_q(q, cq, 7); P6 = paths_k_q(q, cq, 6)
    p7 = [0] * q; p6 = [0] * q
    for a, b in P7: p7[a] |= 1 << b; p7[b] |= 1 << a
    for a, b in P6: p6[a] |= 1 << b; p6[b] |= 1 << a
    free = []
    def ef(v, cur, blk):
        free.append(cur)
        for u in range(v, q):
            if not ((blk >> u) & 1): ef(u + 1, cur | (1 << u), blk | p7[u])
    ef(0, 0, 0)
    A = max(x.bit_count() for x in free)
    p6_of = []
    for S in free:
        nb = 0; tmp = S
        while tmp: lsb = tmp & -tmp; nb |= p6[lsb.bit_length() - 1]; tmp ^= lsb
        p6_of.append(nb)
    def cov(mk): return all(((mk >> a) & 1) or ((mk >> b) & 1) for a, b in cq)
    for i, S in enumerate(free):
        nbS = p6_of[i]
        for j in range(i, len(free)):
            if not (free[j] & nbS) and cov(S | free[j]):
                return A, True
    return A, False

conn_by_n = defaultdict(list)
for g in graph_atlas_g():
    n = g.number_of_nodes()
    if n in (2, 3, 5, 6, 7) and nx.is_connected(g):
        conn_by_n[n].append(g)

Q_list = []
for g in conn_by_n[7]:
    e = g.number_of_edges()
    if 10 <= e <= 17:
        Q_list.append(("7", 7, tuple(sorted((min(a,b), max(a,b)) for a, b in g.edges())), e))
for g in conn_by_n[6]:
    e = g.number_of_edges()
    if 10 <= e <= 15:
        Q_list.append(("6", 6, tuple(sorted((min(a,b), max(a,b)) for a, b in g.edges())), e))
for g5 in conn_by_n[5]:
    for g3 in conn_by_n[3]:
        e = g5.number_of_edges() + g3.number_of_edges()
        if 10 <= e <= 13:
            cq = sorted((min(a,b), max(a,b)) for a, b in g5.edges()) + sorted((5+min(a,b), 5+max(a,b)) for a, b in g3.edges())
            Q_list.append(("5+3", 8, tuple(cq), e))
for g5 in conn_by_n[5]:
    e = g5.number_of_edges() + 1
    if 10 <= e <= 11:
        cq = sorted((min(a,b), max(a,b)) for a, b in g5.edges()) + [(5, 6)]
        Q_list.append(("5+2", 7, tuple(cq), e))

def precompute_q(q, cq):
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
            if a != b and ((ptab[a][b] >> 7) & 1):
                h7_adj[a] |= 1 << b
    order = sorted(range(q), key=lambda a: -degQ[a])
    edges_up_to = [[] for _ in range(q + 1)]
    for i in range(1, q + 1):
        dec = set(order[:i])
        edges_up_to[i] = [(a, b) for a, b in cq if a in dec and b in dec]
    cand_labs = [[la for la in range(16) if la.bit_count() + degQ[a] <= D] for a in range(q)]
    return degQ, ptab, h7_adj, order, edges_up_to, cand_labs

ext4_by_e = {e: get_ext4_orbits(e) for e in range(10, 18)}
up_cache = {}
for e, d in ext4_by_e.items():
    for gi, (F, cap, orbs, _) in d.items():
        for m in orbs:
            if (F, m) not in up_cache:
                up_cache[(F, m)] = compute_up_table(F, m, cap)

open_jobs = []
q_data = {}
qh_closed_jobs = 0; tot_jobs = 0
for q_idx, (shape, q, cq, e) in enumerate(Q_list):
    A, has_adm = qh_analyse_q(q, cq)
    for gi, (F, cap, orbs, _) in ext4_by_e[e].items():
        tot_jobs += 1
        mreq = min(max(m) for m in orbs)
        if (not has_adm) and A < mreq:
            qh_closed_jobs += 1
            continue
        if q_idx not in q_data:
            q_data[q_idx] = precompute_q(q, cq)
        for m in orbs:
            open_jobs.append((e, shape, q_idx, q, cq, gi, F, cap, m))

print(f"Setup ({time.time()-T_START:.2f}s): {len(Q_list)} Qs, {tot_jobs} jobs, {qh_closed_jobs} QH-closed, {len(q_data)} open Qs, {len(open_jobs)} orbit vectors", flush=True)

def solve_vec(q, cq, qinfo, F, cap, m, UP, node_limit=300000):
    degQ, ptab, h7_adj, order, edges_up_to, cand_labs = qinfo
    def bad_up(u, v, k, s): return k >= 1 and UP.get((u, v, k), -1) >= s

    # Exact R1, R2, R3 matching K4D10G.Check & test_early_r2.py:81-118
    r1_forb = [[0] * q for _ in range(q)]
    for a in range(q):
        for b in range(q):
            pm = ptab[a][b]
            fm = 0
            for j in range(1, min(q, 7) + 1):
                if not ((pm >> j) & 1): continue
                if j == 1 and a != b: continue
                if j > 1 and a == b: continue
                for u in range(4):
                    for v in range(4):
                        if (u != v or 8 - j == 1) and bad_up(v, u, 8 - j, j):
                            fm |= 1 << (u * 4 + v)
            r1_forb[a][b] = fm

    self_mask = [0] * q
    for a in range(q):
        fm = r1_forb[a][a]
        mk = 0
        for la in cand_labs[a]:
            ok = True
            for u in range(4):
                if (la >> u) & 1:
                    for v in range(4):
                        if ((la >> v) & 1) and ((fm >> (u * 4 + v)) & 1):
                            ok = False; break
                    if not ok: break
            if ok: mk |= 1 << la
        self_mask[a] = mk

    ok_pair = [[None] * q for _ in range(q)]
    for i in range(q):
        a = order[i]
        for j in range(i + 1, q):
            b = order[j]
            fm = r1_forb[a][b]
            tbl = [0] * 16
            sm_b = self_mask[b]
            la_m = self_mask[a]
            while la_m:
                lsb = la_m & -la_m; la = lsb.bit_length() - 1; la_m ^= lsb
                forb_v = 0
                for u in range(4):
                    if (la >> u) & 1: forb_v |= (fm >> (u * 4)) & 15
                if forb_v == 0:
                    tbl[la] = sm_b
                else:
                    res_m = 0; bm = sm_b
                    while bm:
                        l2 = bm & -bm; lb = l2.bit_length() - 1; bm ^= l2
                        if not (lb & forb_v): res_m |= l2
                    tbl[la] = res_m
            ok_pair[i][j] = tbl

    # r2_forb[u][b][v] = mask of Q-vertices a forbidden in S_u when v in lam[b]
    r2_forb_la = [[[0] * 16 for _ in range(q)] for _ in range(4)]
    for u in range(4):
        for b in range(q):
            per_v = [0] * 4
            for v in range(4):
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
            for la in range(16):
                cm = 0
                for v in range(4):
                    if (la >> v) & 1: cm |= per_v[v]
                r2_forb_la[u][b][la] = cm

    # r3_conf[u][v][a] = mask of Q-vertices b conflicting with a in S_u, b in S_v
    r3_conf = [[[0] * q for _ in range(4)] for _ in range(4)]
    for u in range(4):
        for v in range(4):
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

    lam = [0] * q; cnt = [0, 0, 0, 0]
    nodes = 0; st_early_cap = 0; st_early_r2 = 0; st_leaf_r2 = 0; st_full = 0; aborted = False
    all_q = (1 << q) - 1
    avail = [self_mask[order[i]] for i in range(q)]

    def wcheck(b0, b1, b2, b3):
        nonlocal st_leaf_r2, st_full
        bms = (b0, b1, b2, b3)
        for u in range(4):
            if m[u] > cnt[u]:
                bm = bms[u]
                for a, b in cq:
                    if not ((lam[a] >> u) & 1) and not ((lam[b] >> u) & 1):
                        if ((bm >> a) & 1) and ((bm >> b) & 1):
                            st_leaf_r2 += 1
                            return False
        st_full += 1
        free = sum(D - lam[b].bit_count() - degQ[b] for b in range(q))
        Ssets = [None] * 4
        for u in range(4):
            nW = m[u] - cnt[u]
            if nW <= 0: continue
            E_unc = [(a, b) for a, b in cq if not ((lam[a] >> u) & 1) and not ((lam[b] >> u) & 1)]
            allowed = all_q ^ bms[u]
            adm = []
            def find_cov(ei, cur, blk):
                if ei == len(E_unc):
                    for prev in adm:
                        if (prev & cur) == prev: return
                    adm[:] = [prev for prev in adm if (cur & prev) != cur]
                    adm.append(cur); return
                a, b = E_unc[ei]
                if ((cur >> a) & 1) or ((cur >> b) & 1): find_cov(ei + 1, cur, blk); return
                if ((allowed >> a) & 1) and not ((blk >> a) & 1): find_cov(ei + 1, cur | (1 << a), blk | h7_adj[a])
                if ((allowed >> b) & 1) and not ((blk >> b) & 1): find_cov(ei + 1, cur | (1 << b), blk | h7_adj[b])
            find_cov(0, 0, 0)
            if not adm: return False
            if nW * min(S.bit_count() for S in adm) > free: return False
            Ssets[u] = (nW, adm)
        for u in range(4):
            if Ssets[u] is None: continue
            for v in range(u, 4):
                if Ssets[v] is None: continue
                if u == v and Ssets[u][0] < 2: continue
                if u != v and max(Ssets[u][0], Ssets[v][0]) < 2: continue
                ok_p = False
                rc_uv = r3_conf[u][v]
                for S in Ssets[u][1]:
                    cm = 0; tmp = S
                    while tmp: lsb = tmp & -tmp; cm |= rc_uv[lsb.bit_length() - 1]; tmp ^= lsb
                    for T in Ssets[v][1]:
                        if not (T & cm): ok_p = True; break
                    if ok_p: break
                if not ok_p: return False
        return True

    def rec(i, b0, b1, b2, b3):
        nonlocal nodes, st_early_cap, st_early_r2, aborted
        nodes += 1
        if nodes > node_limit: aborted = True; return False
        if i == q:
            return wcheck(b0, b1, b2, b3)
        if i > 0:
            rem_q = q - i
            e_sub = edges_up_to[i]
            if e_sub:
                bms = (b0, b1, b2, b3)
                for u in range(4):
                    if m[u] > cnt[u] + rem_q:
                        bm = bms[u]
                        for a, b in e_sub:
                            if not ((lam[a] >> u) & 1) and not ((lam[b] >> u) & 1):
                                if ((bm >> a) & 1) and ((bm >> b) & 1):
                                    st_early_r2 += 1
                                    return False
        a = order[i]
        am = avail[i]
        if not am: return False
        saved = avail[i + 1:]
        r2_0 = r2_forb_la[0][a]; r2_1 = r2_forb_la[1][a]
        r2_2 = r2_forb_la[2][a]; r2_3 = r2_forb_la[3][a]
        op_i = ok_pair[i]
        c0, c1, c2, c3 = cnt[0], cnt[1], cnt[2], cnt[3]
        cap0, cap1, cap2, cap3 = cap[0], cap[1], cap[2], cap[3]
        while am:
            lsb = am & -am; la = lsb.bit_length() - 1; am ^= lsb
            n0 = c0 + (la & 1); n1 = c1 + ((la >> 1) & 1)
            n2 = c2 + ((la >> 2) & 1); n3 = c3 + ((la >> 3) & 1)
            if n0 > cap0 or n1 > cap1 or n2 > cap2 or n3 > cap3:
                st_early_cap += 1
                continue
            lam[a] = la
            cnt[0] = n0; cnt[1] = n1; cnt[2] = n2; cnt[3] = n3
            for j in range(i + 1, q):
                avail[j] = saved[j - i - 1] & op_i[j][la]
            if rec(i + 1, b0 | r2_0[la], b1 | r2_1[la], b2 | r2_2[la], b3 | r2_3[la]):
                return True
            if aborted: return False
        cnt[0], cnt[1], cnt[2], cnt[3] = c0, c1, c2, c3
        avail[i + 1:] = saved
        return False

    found = rec(0, 0, 0, 0, 0)
    status = "LIMIT" if aborted else ("OPEN" if found else "CLOSED")
    return status, nodes, st_early_cap, st_early_r2, st_leaf_r2, st_full

if __name__ == "__main__":
    # First verify 100% node-for-node match with /tmp/k4d9/test_early_r2.py on 15 test vectors!
    src = open("/tmp/k4d9/test_early_r2.py").read()
    # Extract only helper functions up to line 251 (avoid executing top-level geng/sample)
    lines = src.splitlines()
    # Find def bounds_U and def gen43_compare
    part = "\n".join([l for l in lines[:251] if not l.startswith("print(") and "subprocess" not in l and "genc8" not in l and "for e in (25" not in l and "g6s" not in l and "t0 =" not in l])
    # Better: just slice from 'def paths_k_q' to line 251!
    idx_start = next(i for i, l in enumerate(lines) if l.startswith("def paths_k_q"))
    idx_end = next(i for i, l in enumerate(lines) if l.startswith("# Build exact same 84-vector"))
    ns = {"itertools": itertools, "D": 9}
    exec("\n".join(lines[idx_start:idx_end]), ns)
    diffs = 0
    for job in open_jobs[::300]:
        ev, shape, q_idx, q, cq, gi, F, cap, m = job
        st1, nd1, ec1, er21, lr21, fl1 = solve_vec(q, cq, q_data[q_idx], F, cap, m, up_cache[(F, m)])
        st2, nd2, lv2 = ns["gen43_compare"](F, list(m), q, list(cq), early_r2=True, node_limit=300000)
        if st1 != st2 or nd1 != nd2:
            diffs += 1
            print(f"  CALIB DIFF: e={ev} sh={shape} F={gi} m={m}: crit3a=({st1},{nd1}) vs plan=({st2},{nd2})", flush=True)
    print(f"Calibration vs test_early_r2.py ({len(open_jobs[::300])} vectors): diffs={diffs}", flush=True)

    # Full sweep of ALL 4,888 orbit vectors!
    by_e = defaultdict(list)
    for job in open_jobs:
        by_e[job[0]].append(job)

    tot_closed = tot_open = tot_limit = tot_done = 0
    tot_nodes = tot_ecap = tot_er2 = tot_lr2 = tot_full = 0
    by_shape = defaultdict(lambda: [0, 0, 0, 0, 0, 0])
    top_vecs = []
    open_list = []
    limit_list = []
    stopped_early = False

    for e in sorted(by_e.keys()):
        jobs_e = by_e[e]
        t_e = time.time()
        e_done = e_cl = e_op = e_lim = 0
        e_nodes = e_ecap = e_er2 = e_lr2 = e_full = 0
        e_max_cl = e_max_full = 0
        for (ev, shape, q_idx, q, cq, gi, F, cap, m) in jobs_e:
            if time.time() - T_START > SOFT_BUDGET:
                stopped_early = True; break
            st, nd, ec, er2, lr2, fl = solve_vec(q, cq, q_data[q_idx], F, cap, m, up_cache[(F, m)])
            e_done += 1; tot_done += 1
            if st == "CLOSED": e_cl += 1; tot_closed += 1
            elif st == "OPEN":
                e_op += 1; tot_open += 1
                if len(open_list) < 20: open_list.append((ev, shape, q, cq, gi, sorted(F), m))
            else:
                e_lim += 1; tot_limit += 1
                if len(limit_list) < 20: limit_list.append((ev, shape, q, cq, gi, m, nd, er2+lr2+fl, fl))
            e_nodes += nd; e_ecap += ec; e_er2 += er2; e_lr2 += lr2; e_full += fl
            tot_nodes += nd; tot_ecap += ec; tot_er2 += er2; tot_lr2 += lr2; tot_full += fl
            bs = by_shape[shape]
            bs[0] += 1; bs[1] += nd; bs[2] += ec; bs[3] += er2; bs[4] += lr2; bs[5] += fl
            cl_nc = er2 + lr2 + fl
            if cl_nc > e_max_cl: e_max_cl = cl_nc
            if fl > e_max_full: e_max_full = fl
            if len(top_vecs) < 20 or cl_nc > top_vecs[-1][0]:
                top_vecs.append((cl_nc, ec, fl, nd, st, e, shape, gi, m))
                top_vecs.sort(reverse=True)
                del top_vecs[20:]
        print(f"  e={e:2d}: done={e_done:4d}/{len(jobs_e):4d} CL={e_cl:4d} OPEN={e_op:2d} LIM={e_lim:2d} | nodes={e_nodes:9d} | er2={e_er2:7d} lr2={e_lr2:6d} full={e_full:6d} (noCap={e_er2+e_lr2+e_full:7d}, ecap={e_ecap:7d}) | max_noCap={e_max_cl:6d} max_full={e_max_full:5d} ({time.time()-t_e:.1f}s)", flush=True)
        if stopped_early:
            print(f"  [SOFT_BUDGET {SOFT_BUDGET}s reached after {tot_done}/{len(open_jobs)} vectors]", flush=True)
            break

    print(f"\n=== EXACT TOTAL (4,3) SWEEP ({tot_done}/{len(open_jobs)} orbit vecs, {time.time()-T_START:.1f}s) ===")
    print(f"  Status: CLOSED={tot_closed}, OPEN={tot_open}, LIMIT={tot_limit}")
    print(f"  Nodes:  {tot_nodes}")
    print(f"  Leaves: early_r2={tot_er2}, leaf_r2={tot_lr2}, full(wcheck)={tot_full}  =>  cert_leaves(no_cap)={tot_er2+tot_lr2+tot_full}")
    print(f"  Extra:  early_cap={tot_ecap}  =>  cert_leaves(with_early_cap)={tot_er2+tot_lr2+tot_full+tot_ecap}")
    print("  By Q-shape:")
    for sh, (c, nd, ec, er2, lr2, fl) in sorted(by_shape.items()):
        print(f"    shape={sh:3s}: vecs={c:4d}, nodes={nd:9d}, er2={er2:7d}, lr2={lr2:6d}, full={fl:6d}, noCap={er2+lr2+fl:7d}, ecap={ec:7d}")
    print("  Top 15 heaviest vectors (noCap, ecap, full, nodes, status, e, shape, F_id, m):")
    for row in top_vecs[:15]:
        print("   ", row)
    if open_list:
        print(f"  OPEN VECTORS (showing {len(open_list)} of {tot_open}):")
        for row in open_list:
            print("   ", row)
    if limit_list:
        print(f"  LIMIT VECTORS (showing {len(limit_list)} of {tot_limit}):")
        for row in limit_list:
            print("   ", row)
