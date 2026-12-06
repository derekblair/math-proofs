# Neon brainstorm/plan, not a proof; native review pending
"""Exact measurements at Delta=9 for (4,3), (4,2), (5,2), (6,1), (3,3), (2,5) survivors, and (1,6) n=12 check."""

import itertools
import time
import collections
import subprocess
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

D = 9

ATLAS = {u: [(gi, g) for gi, g in enumerate(graph_atlas_g()) if g.number_of_nodes() == u] for u in range(2, 8)}
CONN = {u: [g for _, g in ATLAS[u] if nx.is_connected(g)] for u in range(2, 8)}

def all_cycles(u):
    cyc = []
    for L in range(3, u + 1):
        for S in itertools.combinations(range(u), L):
            for p in itertools.permutations(S[1:]):
                if p[0] < p[-1]:
                    c = (S[0],) + p
                    es = tuple((min(c[i], c[(i+1)%L]), max(c[i], c[(i+1)%L])) for i in range(L))
                    cyc.append((L, es))
    return cyc

CYC_CACHE = {u: all_cycles(u) for u in range(3, 7)}

def bounds_U(u, F, m, cap):
    c = {}
    for x, y in itertools.combinations(range(u), 2):
        if (x, y) in F: c[(x, y)] = max(0, min(m[x], m[y]) - 2)
    r = {}
    for x, y in itertools.combinations(range(u), 2):
        best = c.get((x, y), 0)
        for v in range(u):
            if v == x or v == y: continue
            k1 = (x, v) if x < v else (v, x)
            k2 = (y, v) if y < v else (v, y)
            if k1 in c and k2 in c:
                val = c[k1] + c[k2] - cap[v]
                if val > best: best = val
        r[(x, y)] = best
    return r

def extU_closes(u, F, m, cap):
    r = bounds_U(u, F, m, cap)
    for L, es in CYC_CACHE[u]:
        need_conn = 8 - L
        if need_conn < 0 or need_conn > L: continue
        fe = [e for e in es if e in F]
        ge = [e for e in es if e not in F]
        extra = need_conn - len(fe)
        if extra < 0 or extra > len(ge): continue
        ge_r = sorted((r[e] for e in ge), reverse=True)[:extra] if extra else []
        rs = sorted([r[e] for e in fe] + ge_r)
        if all(rs[i] >= i + 1 for i in range(need_conn)): return True
    return False

def k4p_closes(u, F, m, cap):
    for K in itertools.combinations(range(u), 4):
        if any((a, b) in F for a, b in itertools.combinations(K, 2)): continue
        for v in range(u):
            if v in K: continue
            nn = [k for k in K if (min(k, v), max(k, v)) in F]
            if len(nn) in (3, 4):
                Rs = [max(0, min(m[k], m[v]) - 2) for k in nn]
                if min(Rs) >= 3 and sum(Rs) > cap[v]:
                    return True
    return False

def get_bad_vecs(u, eout):
    cyc_u = CYC_CACHE[u]
    out = []
    for gi, g in ATLAS[u]:
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        dF = [g.degree(x) for x in range(u)]
        cap = [min(D, D - (u - 1) + dF[x]) for x in range(u)]
        need = 43 - (u * (u - 1) // 2 - len(F)) - eout
        if sum(cap) < need: continue
        fe_set = set()
        for L, es in cyc_u:
            fe = tuple(sorted(e for e in es if e in F))
            if L + len(fe) == 8: fe_set.add(fe)
        fe_list = sorted(fe_set, key=len)
        suf = [0] * (u + 1)
        for i in range(u - 1, -1, -1): suf[i] = suf[i + 1] + cap[i]
        def ok_fast(n):
            for fe in fe_list:
                rs = sorted(min(n[a], n[b]) for a, b in fe)
                if all(rs[i] >= i + 3 for i in range(len(fe))): return True
            return False
        cur = [0] * u
        def rec(i, rem):
            if i == u:
                if rem == 0 and not ok_fast(cur):
                    out.append((gi, F, tuple(cur), tuple(cap)))
                return
            lo = max(0, rem - suf[i + 1])
            hi = min(cap[i], rem)
            for v in range(lo, hi + 1):
                cur[i] = v; rec(i + 1, rem - v)
        rec(0, max(need, 0))
    return out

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
                lsb = rem & -rem
                y = lsb.bit_length() - 1
                rem ^= lsb
                stack.append((y, mask | lsb, d + 1))
    return P

# --- Fast genU at Delta = 9 (parametric in NU = |U|, with node counter and node limit) ---
def genU_check(NU, F, m, q, cq, node_limit=50000):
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

    # Precompute bitmask tables for fast R1/R2/R3:
    # r1_forb[a][b] = list of (u, v) forbidden when u in lam[a] and v in lam[b]
    r1_forb = [[0] * q for _ in range(q)] # store as bitmask over (u*NU + v)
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

    # r2_forb[u][b][v] = mask of Q-vertices a that CANNOT be in S_t (t in W(u)) if v in lam[b]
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

    # h7_adj[a] = mask of b with (a,b) in P7
    h7_adj = [0] * q
    if q >= 7:
        for a, b in PJ.get(7, ()):
            h7_adj[a] |= (1 << b); h7_adj[b] |= (1 << a)

    # r3_conf[u][v][a] = mask of b incompatible with a for (u,v)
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

    # Candidate labels (bitmasks 0..(1<<NU)-1) filtered by self-R1 and degree
    order = sorted(range(q), key=lambda a: -degQ[a])
    cand_labs = []
    for a in range(q):
        cands = []
        self_f = r1_forb[a][a]
        for lm in range(1 << NU):
            if lm.bit_count() + degQ[a] > D: continue
            # check self R1
            ok = True
            for u in range(NU):
                if not ((lm >> u) & 1): continue
                for v in range(NU):
                    if ((lm >> v) & 1) and ((self_f >> (u * NU + v)) & 1):
                        ok = False; break
                if not ok: break
            if ok: cands.append(lm)
        cand_labs.append(cands)

    # Precompute pair compatibility between (a, lm_a) and (b, lm_b)
    def pair_ok(a, la, b, lb):
        f_ab = r1_forb[a][b]
        if not f_ab: return True
        for u in range(NU):
            if not ((la >> u) & 1): continue
            for v in range(NU):
                if ((lb >> v) & 1) and ((f_ab >> (u * NU + v)) & 1):
                    return False
        return True

    lam = [0] * q
    cnt = [0] * NU
    nodes = 0
    wchecks = 0
    aborted = False

    def wcheck():
        nonlocal wchecks
        wchecks += 1
        free = sum(D - lam[b].bit_count() - degQ[b] for b in range(q))
        Ssets = [None] * NU
        for u in range(NU):
            nW = m[u] - cnt[u]
            if nW <= 0: continue
            E_unc = [(a, b) for a, b in cq if not ((lam[a] >> u) & 1) and not ((lam[b] >> u) & 1)]
            # Forbidden Q-vertices for S_t
            bmask = 0
            for b in range(q):
                lb = lam[b]
                for v in range(NU):
                    if (lb >> v) & 1:
                        bmask |= r2_forb[u][b][v]
            # Fast reject: any uncovered edge with both endpoints in bmask!
            for a, b in E_unc:
                if ((bmask >> a) & 1) and ((bmask >> b) & 1):
                    return False
            # Enumerate minimal admissible S avoiding bmask
            allowed = ((1 << q) - 1) ^ bmask
            adm = []
            # Simple branch over E_unc to find minimal covers inside allowed, P7-free
            def find_cov(ei, cur, blocked_p7):
                if ei == len(E_unc):
                    # check minimality
                    for prev in adm:
                        if (prev & cur) == prev: return
                    # remove supersets
                    adm[:] = [prev for prev in adm if (cur & prev) != cur]
                    adm.append(cur)
                    return
                a, b = E_unc[ei]
                if ((cur >> a) & 1) or ((cur >> b) & 1):
                    find_cov(ei + 1, cur, blocked_p7); return
                if ((allowed >> a) & 1) and not ((blocked_p7 >> a) & 1):
                    find_cov(ei + 1, cur | (1 << a), blocked_p7 | h7_adj[a])
                if ((allowed >> b) & 1) and not ((blocked_p7 >> b) & 1):
                    find_cov(ei + 1, cur | (1 << b), blocked_p7 | h7_adj[b])
            find_cov(0, 0, 0)
            if not adm: return False
            mins = min(S.bit_count() for S in adm)
            if nW * mins > free: return False
            Ssets[u] = (nW, adm)
        # R3 pairs
        for u in range(NU):
            if Ssets[u] is None: continue
            for v in range(u, NU):
                if Ssets[v] is None: continue
                if u == v and Ssets[u][0] < 2: continue
                if u != v and max(Ssets[u][0], Ssets[v][0]) < 2: continue
                ok_pair = False
                for S in Ssets[u][1]:
                    # build conflict mask on T from S
                    cm = 0; tmp = S
                    while tmp:
                        lsb = tmp & -tmp
                        cm |= r3_conf[u][v][lsb.bit_length() - 1]
                        tmp ^= lsb
                    for T in Ssets[v][1]:
                        if not (T & cm):
                            ok_pair = True; break
                    if ok_pair: break
                if not ok_pair: return False
        return True

    def rec(i):
        nonlocal nodes, aborted
        nodes += 1
        if nodes > node_limit:
            aborted = True
            return False
        if i == q:
            return wcheck()
        a = order[i]
        for la in cand_labs[a]:
            # R4 cap check incremental
            over = False
            for u in range(NU):
                if ((la >> u) & 1) and cnt[u] + 1 > cap[u]:
                    over = True; break
            if over: continue
            ok = True
            for prev_idx in range(i):
                b = order[prev_idx]
                if not pair_ok(a, la, b, lam[b]):
                    ok = False; break
            if not ok: continue
            lam[a] = la
            for u in range(NU):
                if (la >> u) & 1: cnt[u] += 1
            if rec(i + 1):
                return True
            for u in range(NU):
                if (la >> u) & 1: cnt[u] -= 1
            if aborted:
                return False
        return False

    found = rec(0)
    if aborted: return "LIMIT", nodes, wchecks
    return ("OPEN" if found else "CLOSED"), nodes, wchecks

# --- 1. Cell (6,1) ---
print("=== 1. Cell (6,1) at Delta=9: genU(NU=6) on remaining 26 vectors (e=2,3) ===")
Q61 = {2: (3, [(0,1),(1,2)]), 3: (3, [(0,1),(1,2),(0,2)])}
for e in [2, 3]:
    bad6 = [x for x in get_bad_vecs(6, e) if not extU_closes(6, x[1], x[2], x[3]) and not k4p_closes(6, x[1], x[2], x[3])]
    q, cq = Q61[e]
    cl = op = lim = tot_n = 0
    for gi, F, m, cap in bad6:
        st, nd, _ = genU_check(6, F, m, q, cq, node_limit=100000)
        tot_n += nd
        if st == "CLOSED": cl += 1
        elif st == "OPEN": op += 1
        else: lim += 1
    print(f"  (6,1) e={e}: {len(bad6)} vecs -> CLOSED={cl}, OPEN={op}, LIMIT={lim} (total nodes={tot_n})")

# --- 2. Cell (5,2) ---
print("\n=== 2. Cell (5,2) at Delta=9: e=5..7 and Lemma-Q residues (e=9,10) ===")
# Q's for T=2, e in 5..7:
# {5}: conn 5v (e=5,6,7); {4}: conn 4v (e=5,6); {3,3}: K3+K3(6), K3+P3(5)
Q52 = collections.defaultdict(list)
for g in CONN[5]:
    e = g.number_of_edges()
    if 5 <= e <= 10: Q52[e].append((f"C5_{e}", 5, list(g.edges())))
for g in CONN[4]:
    e = g.number_of_edges()
    if 5 <= e <= 6: Q52[e].append((f"C4_{e}", 4, list(g.edges())))
Q52[6].append(("K3+K3", 6, [(0,1),(1,2),(0,2),(3,4),(4,5),(3,5)]))
Q52[5].append(("K3+P3", 6, [(0,1),(1,2),(0,2),(3,4),(4,5)]))
for e in [5, 6, 7]:
    bad5 = [x for x in get_bad_vecs(5, e) if not extU_closes(5, x[1], x[2], x[3]) and not k4p_closes(5, x[1], x[2], x[3])]
    tot_jobs = cl = op = lim = tot_n = 0
    for qname, q, cq in Q52[e]:
        for gi, F, m, cap in bad5:
            tot_jobs += 1
            st, nd, _ = genU_check(5, F, m, q, cq, node_limit=50000)
            tot_n += nd
            if st == "CLOSED": cl += 1
            elif st == "OPEN": op += 1
            else: lim += 1
    print(f"  (5,2) e={e}: {len(Q52[e])} Q x {len(bad5)} vecs = {tot_jobs} pairs -> CLOSED={cl}, OPEN={op}, LIMIT={lim} (nodes={tot_n})")

# Lemma-Q residues at e=9, 10:
for e in [9, 10]:
    bad_lq = []
    for gi, g in ATLAS[5]:
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        d = [g.degree(x) for x in range(5)]
        cap = [min(D, D - 4 + d[x]) for x in range(5)]
        need = 43 - (10 - len(F)) - e
        if sum(cap) < need: continue
        G = {x: [y for y in range(5) if y != x and (min(x,y), max(x,y)) not in F] for x in range(5)}
        for n in itertools.product(*[range(c + 1) for c in cap]):
            if sum(n) != need: continue
            if any(n[x] >= 3 and n[z] >= 3 for y in range(5) for x, z in itertools.combinations(G[y], 2)): continue
            if extU_closes(5, F, n, cap): continue
            bad_lq.append((gi, F, n, cap))
    qname, q, cq = Q52[e][0] # unique K5-e (e=9) and K5 (e=10)
    cl = op = lim = tot_n = 0
    for gi, F, m, cap in bad_lq:
        st, nd, _ = genU_check(5, F, m, q, cq, node_limit=50000)
        tot_n += nd
        if st == "CLOSED": cl += 1
        elif st == "OPEN": op += 1
        else: lim += 1
    print(f"  (5,2) Lemma-Q residue e={e} ({qname}): {len(bad_lq)} vecs after ext5 -> CLOSED={cl}, OPEN={op}, LIMIT={lim} (nodes={tot_n})")

# --- 3. Cell (4,2) ---
print("\n=== 3. Cell (4,2) at Delta=9: 2 ext4-open vectors at e=10 (Q=K5) ===")
bad42 = [x for x in get_bad_vecs(4, 10) if not extU_closes(4, x[1], x[2], x[3])]
K5 = list(itertools.combinations(range(5), 2))
for gi, F, m, cap in bad42:
    st, nd, _ = genU_check(4, F, m, 5, K5, node_limit=50000)
    print(f"  (4,2) F_id={gi} F={sorted(F)} m={m} -> gen43: {st} (nodes={nd})")

# --- 4. Cell (3,3) survivor ---
print("\n=== 4. Cell (3,3) at Delta=9: 1 QH-open graph at e=16 ===")
gs33 = [g for g in CONN[7] if g.number_of_edges() == 16]
g0 = gs33[0]
# At e=16, e(G[U])=0 -> F = K3, m = (9,9,9)
st, nd, _ = genU_check(3, {(0,1),(1,2),(0,2)}, (9,9,9), 7, list(g0.edges()), node_limit=50000)
print(f"  (3,3) 7v e=16 #0 (degs={sorted(d for _,d in g0.degree())}): genU(NU=3) -> {st} (nodes={nd})")

# --- 5. Cell (4,3) FULL Q-list + QH + stratified gen43 test ---
print("\n=== 5. Cell (4,3) at Delta=9: Full Q-list (e=10..17), QH filter, and gen43 scaling ===")
def qh_check_q(q, cq):
    if q < 7: return q, True
    P7 = paths_k_q(q, cq, 7); P6 = paths_k_q(q, cq, 6)
    p7_adj = [0]*q; p6_adj = [0]*q
    for a, b in P7: p7_adj[a] |= (1<<b); p7_adj[b] |= (1<<a)
    for a, b in P6: p6_adj[a] |= (1<<b); p6_adj[b] |= (1<<a)
    free = []
    def enum_free(v, cur, blk):
        free.append(cur)
        for u in range(v, q):
            if not ((blk >> u) & 1): enum_free(u+1, cur|(1<<u), blk|p7_adj[u])
    enum_free(0, 0, 0)
    A = max(m.bit_count() for m in free)
    p6_of = []
    for S in free:
        nb = 0; tmp = S
        while tmp:
            lsb = tmp & -tmp; nb |= p6_adj[lsb.bit_length()-1]; tmp ^= lsb
        p6_of.append(nb)
    def is_cov(mask):
        for a, b in cq:
            if not (((mask>>a)&1) or ((mask>>b)&1)): return False
        return True
    pairOK = False
    for i, S in enumerate(free):
        nbS = p6_of[i]
        for j in range(i, len(free)):
            if not (free[j] & nbS) and is_cov(S | free[j]):
                pairOK = True; break
        if pairOK: break
    return A, pairOK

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

print(f"  Total (4,3) Q's (e=10..17): {len(Qs43)} by shape: {dict(collections.Counter(s for *_,s in Qs43))}")

ext4_F = {}
for e in range(10, 18):
    d = collections.defaultdict(list)
    for gi, F, m, cap in get_bad_vecs(4, e):
        if not extU_closes(4, F, m, cap):
            d[gi].append((F, m, cap))
    ext4_F[e] = d

tot_jobs = qh_cl = open_jobs = open_vecs = 0
open_by_e = collections.Counter()
vecs_by_e = collections.Counter()
open_by_shape = collections.Counter()
vecs_by_shape = collections.Counter()
# Collect sample of open vectors per e for gen43 testing!
samples_by_e = collections.defaultdict(list)

for name, q, cq, shape in Qs43:
    e = len(cq)
    A, pairOK = qh_check_q(q, cq)
    for gi, vecs in ext4_F[e].items():
        tot_jobs += 1
        if (not pairOK) and all(max(m) > A for _, m, _ in vecs):
            qh_cl += 1
        else:
            open_jobs += 1
            open_vecs += len(vecs)
            open_by_e[e] += 1
            vecs_by_e[e] += len(vecs)
            open_by_shape[shape] += 1
            vecs_by_shape[shape] += len(vecs)
            if len(samples_by_e[e]) < 12:
                # pick one representative vector (lowest max or first)
                samples_by_e[e].append((name, q, cq, shape, gi, vecs[0][0], vecs[0][1]))

print(f"  (4,3) jobs after ext4: total={tot_jobs}, QH-closed={qh_cl}, OPEN={open_jobs} jobs ({open_vecs} vectors)")
print("  Compare D=10: total=1,470 -> QH-closed=1,237 -> ext4-closed=151 -> OPEN=82 jobs (261 vectors)!")
print("  D=9 open jobs by e   :", sorted(open_by_e.items()))
print("  D=9 open vecs by e   :", sorted(vecs_by_e.items()))
print("  D=9 open jobs by shp :", dict(open_by_shape))
print("  D=9 open vecs by shp :", dict(vecs_by_shape))

print("\n--- Stratified gen43(D=9) probe on open (4,3) vectors (up to 12 per e, node_limit=25000) ---")
for e in range(10, 18):
    samps = samples_by_e[e]
    cl = op = lim = 0; nds = []
    for name, q, cq, shape, gi, F, m in samps:
        st, nd, _ = genU_check(4, F, m, q, cq, node_limit=25000)
        nds.append(nd)
        if st == "CLOSED": cl += 1
        elif st == "OPEN": op += 1
        else: lim += 1
    avg_nd = sum(nds)/len(nds) if nds else 0
    max_nd = max(nds) if nds else 0
    print(f"  e={e:2d} (sample {len(samps):2d}/{vecs_by_e[e]:5d} vecs): CLOSED={cl:2d}, OPEN={op:2d}, LIMIT={lim:2d} | avg_nodes={avg_nd:7.1f}, max_nodes={max_nd:5d}", flush=True)
