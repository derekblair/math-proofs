# Neon critique of a plan, not a proof; native review pending
"""Section (3) independent feasibility measurements:
  1. Exact verification & diagnosis of the (4,3) OPEN=1 vector (Q=K_{2,5}, F=K3+K1, m=(6,8,8,8))
     against test_early_r2.py (both base and early_r2) + exact surviving lam(s) + CEGAR-SAT check.
  2. Exact (4,3) module-count & packing analysis from the 4,888-orbit sweep (excl. 3 SC-cut 5+3 Qs).
  3. Exact Big34_8 (8v, e>=16, D<=9, 6a+2e<=78) tree measurement (UNMEASURED by plan!).
  4. Exact 9v (e>=19, D<=9) tree measurement WITHOUT (3,4)'s invalid QH pruning (for (2,5)+(1,6)!),
     vs WITH (3,4)'s QH pruning (reproducing plan's invalid 21.5k citation!).
  5. Exact Big34_9 (9v, e>=16, D<=9, 6a+2e<=78) tree & gen9lean.py (L=400, WQ=4, <=100 leaves) module count
     + exact anatomy of the 535 labelled survivors (dense, disconnected, SC-cut, unique iso classes!).
"""

import itertools
import time
import networkx as nx
from collections import Counter

D = 9

# ==============================================================================
# 1. DIAGNOSE THE (4,3) OPEN=1 VECTOR: Q = K_{2,5}, F = K3+K1, m = (6,8,8,8)
# ==============================================================================
print("=== 1. DIAGNOSIS OF (4,3) OPEN=1 VECTOR (Q = K_{2,5}, F = K3+K1, m = (6,8,8,8)) ===", flush=True)
cq_k25 = [(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6)]
F_k25 = {(1,2),(1,3),(2,3)}
m_k25 = [6, 8, 8, 8]

# Confirm using /tmp/k4d9/test_early_r2.py's EXACT unmodified gen43_compare!
lines = open("/tmp/k4d9/test_early_r2.py").read().splitlines()
idx_start = next(i for i, l in enumerate(lines) if l.startswith("def paths_k_q"))
idx_end = next(i for i, l in enumerate(lines) if l.startswith("# Build exact same 84-vector"))
ns = {"itertools": itertools, "D": 9}
exec("\n".join(lines[idx_start:idx_end]), ns)

r_base = ns["gen43_compare"](F_k25, m_k25, 7, cq_k25, early_r2=False, node_limit=500000)
r_er2  = ns["gen43_compare"](F_k25, m_k25, 7, cq_k25, early_r2=True, node_limit=500000)
print(f"  plan's test_early_r2.gen43_compare (early_r2=False): {r_base}")
print(f"  plan's test_early_r2.gen43_compare (early_r2=True) : {r_er2}")

# Also find and print the exact surviving lam assignment(s) by modifying a local copy to enumerate ALL passing lam's!
def find_open_lams_k25():
    q = 7; cq = cq_k25; F = F_k25; m = m_k25; NU = 4
    cap = [6, 8, 8, 8]
    r = ns["bounds_U"](4, F, m, cap)
    adjU = lambda a, b: ((a, b) if a < b else (b, a)) not in F
    UP = {}
    for L in range(1, 5):
        for seq in itertools.permutations(range(4), L):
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
    degQ = [5, 5, 2, 2, 2, 2, 2]
    PJ = {j: ns["paths_k_q"](q, cq, j) for j in range(2, 8)}
    def pj(a, b, j): return (a == b) if j == 1 else (a != b and tuple(sorted((a, b))) in PJ.get(j, ()))
    print(f"  K2,5 path lengths present: { {j: len(PJ[j]) for j in range(2, 8)} }")
    r1_forb = [[0]*q for _ in range(q)]
    for a in range(q):
        for b in range(q):
            mk = 0
            for j in range(1, 8):
                if not pj(a, b, j): continue
                for u in range(4):
                    for v in range(4):
                        if (u != v or 8 - j == 1) and bad_up(v, u, 8 - j, j):
                            mk |= 1 << (u*4 + v)
            r1_forb[a][b] = mk
    r2_forb = [[[0]*4 for _ in range(q)] for _ in range(4)]
    for u in range(4):
        for b in range(q):
            for v in range(4):
                ma = 0
                for a in range(q):
                    for j in range(1, 7):
                        if pj(a, b, j) and (u != v or 7 - j == 1) and bad_up(v, u, 7 - j, j + 1):
                            ma |= 1 << a; break
                r2_forb[u][b][v] = ma
    r3_conf = [[[0]*q for _ in range(4)] for _ in range(4)]
    for u in range(4):
        for v in range(4):
            for a in range(q):
                mb = 0
                for b in range(q):
                    for j in range(1, 6):
                        if pj(a, b, j) and (u != v or 6 - j == 1) and bad_up(v, u, 6 - j, j + 2):
                            mb |= 1 << b; break
                r3_conf[u][v][a] = mb
    # Check candidate labels on hubs 0, 1 and leaves 2..6
    cands = []
    for a in range(q):
        cs = []
        for lm in range(16):
            if lm.bit_count() + degQ[a] > D: continue
            if any(((lm>>u)&1) and ((lm>>v)&1) and ((r1_forb[a][a]>>(u*4+v))&1) for u in range(4) for v in range(4)):
                continue
            cs.append(lm)
        cands.append(cs)
    def pair_ok(a, la, b, lb):
        fm = r1_forb[a][b]
        for u in range(4):
            if (la>>u)&1:
                for v in range(4):
                    if ((lb>>v)&1) and ((fm>>(u*4+v))&1): return False
        return True
    # Find first few passing complete labellings
    passing = []
    lam = [0]*q; cnt = [0]*4
    def dfs(i):
        if len(passing) >= 5: return
        if i == q:
            free = sum(D - lam[b].bit_count() - degQ[b] for b in range(q))
            Ssets = [None]*4
            for u in range(4):
                nW = m[u] - cnt[u]
                if nW <= 0: continue
                bm = 0
                for b in range(q):
                    for v in range(4):
                        if (lam[b]>>v)&1: bm |= r2_forb[u][b][v]
                E_unc = [(a,b) for a,b in cq if not ((lam[a]>>u)&1) and not ((lam[b]>>u)&1)]
                allowed = ((1<<q)-1) ^ bm
                adm = []
                def fc(ei, cur):
                    if ei == len(E_unc):
                        if not any((p & cur) == p for p in adm):
                            adm[:] = [p for p in adm if (cur & p) != cur]
                            adm.append(cur)
                        return
                    a, b = E_unc[ei]
                    if ((cur>>a)&1) or ((cur>>b)&1): fc(ei+1, cur); return
                    if (allowed>>a)&1: fc(ei+1, cur|(1<<a))
                    if (allowed>>b)&1: fc(ei+1, cur|(1<<b))
                fc(0, 0)
                if not adm or nW * min(S.bit_count() for S in adm) > free: return
                Ssets[u] = (nW, adm)
            for u in range(4):
                if Ssets[u] is None: continue
                for v in range(u, 4):
                    if Ssets[v] is None: continue
                    if u == v and Ssets[u][0] < 2: continue
                    if u != v and max(Ssets[u][0], Ssets[v][0]) < 2: continue
                    if not any(not (T & (sum(0 for _ in ()) or eval_cm(r3_conf[u][v], S))) for S in Ssets[u][1] for T in Ssets[v][1]):
                        return
            passing.append((list(lam), list(cnt), free, {u: (Ssets[u][0], [bin(x) for x in Ssets[u][1][:3]]) for u in range(4) if Ssets[u]}))
            return
        for la in cands[i]:
            if any(((la>>u)&1) and cnt[u]+1 > cap[u] for u in range(4)): continue
            if any(not pair_ok(i, la, j, lam[j]) for j in range(i)): continue
            lam[i] = la
            for u in range(4): cnt[u] += (la>>u)&1
            dfs(i + 1)
            for u in range(4): cnt[u] -= (la>>u)&1
    def eval_cm(rc, S):
        cm = 0
        for a in range(q):
            if (S>>a)&1: cm |= rc[a]
        return cm
    dfs(0)
    print(f"  Sample passing labellings ({len(passing)} found):")
    for row in passing[:3]:
        print("   ", row)

find_open_lams_k25()

# ==============================================================================
# 2. EXACT Big34_8 (8v, e>=16, D<=9, 6a+2e<=78) AND 9v TREES (WITH & WITHOUT QH!)
# ==============================================================================
def run_big_tree(N, emin, rhs, use_qh=True, order_mode="lex", node_cap=500000, collect_survs=False, build_tree_for_split=False):
    """Exact 2-level individualisation tree for N in {8, 9}, C8-free, deg <= D, e >= emin.
    Supports both lex (exp_gs9_qt.c) and colex (gs9e.c) pair orders, with or without QH pruning,
    and optional gen9lean.py exact module-cut counting (L=400, WQ=4, <=100 leaves)."""
    t0 = time.time()
    pairs = []
    if order_mode == "lex":
        for a in range(N):
            for b in range(a + 1, N): pairs.append((a, b))
    else: # colex (exact gs9e.c:61!)
        for b in range(1, N):
            for a in range(b): pairs.append((a, b))
    P = len(pairs)
    pid = [[-1]*N for _ in range(N)]
    inc = [0]*N
    for i, (a, b) in enumerate(pairs):
        pid[a][b] = pid[b][a] = i
        inc[a] |= 1 << i; inc[b] |= 1 << i
    full_p = (1 << P) - 1

    # Fast P7 / C8 check on N vertices
    def has_p7(adj, src, dst):
        # 8-vertex path src -> ... -> dst (length 7 edges)
        st = [(src, 1 << src, 1)]
        while st:
            x, mk, d = st.pop()
            if d == 7:
                if (adj[x] >> dst) & 1: return True
                continue
            rem = adj[x] & ~mk
            while rem:
                lsb = rem & -rem; y = lsb.bit_length() - 1; rem ^= lsb
                if y != dst:
                    st.append((y, mk | lsb, d + 1))
        return False

    def qh_closed(adj, sum_dhi):
        # Compute P6 and P7 masks on N vertices
        p6 = [0]*N; p7 = [0]*N
        for s in range(N):
            st = [(s, 1 << s, 1)]
            while st:
                x, mk, d = st.pop()
                if d == 6: p6[s] |= 1 << x
                if d == 7: p7[s] |= 1 << x; continue
                rem = adj[x] & ~mk
                while rem:
                    lsb = rem & -rem; y = lsb.bit_length() - 1; rem ^= lsb
                    st.append((y, mk | lsb, d + 1))
        free = []
        amax = 0
        def ef(v, cur, blk):
            nonlocal amax
            free.append(cur)
            c = cur.bit_count()
            if c > amax: amax = c
            for u in range(v, N):
                if not ((blk >> u) & 1): ef(u + 1, cur | (1 << u), blk | p7[u])
        ef(0, 0, 0)
        if 6 * amax + sum_dhi > rhs: return False
        p6_of = []
        for S in free:
            nb = 0; tmp = S
            while tmp: lsb = tmp & -tmp; nb |= p6[lsb.bit_length() - 1]; tmp ^= lsb
            p6_of.append(nb)
        edges = [(a, b) for a in range(N) for b in range(a+1, N) if (adj[a] >> b) & 1]
        for i, S in enumerate(free):
            nbS = p6_of[i]
            for j in range(i, len(free)):
                T = free[j]
                if T & nbS: continue
                U = S | T
                if all(((U >> a) & 1) or ((U >> b) & 1) for a, b in edges):
                    return False
        return True

    stats = {"roots": 0, "nodes": 0, "leaves": 0, "qh": 0, "sum": 0, "deg": 0, "surv": 0, "forb": 0, "aborted": False}
    survs = []
    # For gen9lean.py exact module splitting: each dfs returns (weight, leaves, cuts_cnt)
    # Wait: let's compute exact gen9lean.py module count per root directly!
    # In gen9lean.py: fits(w, l) := w <= 400.0 and l <= 100.
    # For a root tree t: if fits(t) => 1 module! Else cut into maximal fitting subtrees (1 mod per subtree? Wait: gen9lean.py packs small subtrees or emits 1 mod per cut? Let's check: gen9lean.py emits 1 module per cut + 1 skeleton module per root!).
    # Wait: let's compute exact (w, l, sub_mods) on each root!
    tot_w = 0.0
    tot_mods = 0

    for d0 in range(1, min(N - 1, D) + 1):
        for k1 in range(0, d0):
            for k2 in range(0, (N - 1) - d0 + 1):
                if 1 + k1 + k2 > d0: continue
                stats["roots"] += 1
                A = 0; F = 0
                for v in range(1, d0 + 1): A |= 1 << pid[0][v]
                for v in range(d0 + 1, N): F |= 1 << pid[0][v]
                for v in range(2, 2 + k1): A |= 1 << pid[1][v]
                for v in range(2 + k1, d0 + 1): F |= 1 << pid[1][v]
                for v in range(d0 + 1, d0 + k2 + 1): A |= 1 << pid[1][v]
                for v in range(d0 + k2 + 1, N): F |= 1 << pid[1][v]
                ge = []
                for v in range(1, N): ge.append((0, v))
                for v in range(2, d0 + 1): ge.append((1, v))
                cstarts = [2, 2 + k1, d0 + 1, d0 + k2 + 1]
                cends   = [2 + k1, d0 + 1, d0 + k2 + 1, N]
                for c in range(4):
                    for v in range(cstarts[c], cends[c] - 1):
                        ge.append((v, v + 1))

                def dfs(A, F):
                    if stats["aborted"]: return (0.0, 0, [])
                    stats["nodes"] += 1
                    if stats["nodes"] > node_cap:
                        stats["aborted"] = True; return (0.0, 0, [])
                    dlo = [(A & inc[v]).bit_count() for v in range(N)]
                    dhi = [min(D, (N - 1) - (F & inc[v]).bit_count()) for v in range(N)]
                    ch = True
                    while ch:
                        ch = False
                        for u, v in ge:
                            if dhi[v] > dhi[u]: dhi[v] = dhi[u]; ch = True
                            if dlo[u] < dlo[v]: dlo[u] = dlo[v]; ch = True
                    for v in range(N):
                        if dlo[v] > dhi[v]:
                            stats["leaves"] += 1; stats["deg"] += 1
                            return (1.0, 1, None)
                    sd = sum(dhi)
                    if sd < 2 * emin:
                        stats["leaves"] += 1; stats["sum"] += 1
                        return (1.0, 1, None)
                    adj = [0]*N
                    tmp = A
                    while tmp:
                        lsb = tmp & -tmp; p = lsb.bit_length() - 1; tmp ^= lsb
                        a, b = pairs[p]; adj[a] |= 1 << b; adj[b] |= 1 << a
                    undec = full_p ^ (A | F)
                    nforb = 0
                    tmp = undec
                    while tmp:
                        lsb = tmp & -tmp; p = lsb.bit_length() - 1; tmp ^= lsb
                        a, b = pairs[p]
                        if has_p7(adj, a, b):
                            F |= lsb; nforb += 1
                    stats["forb"] += nforb
                    fw = 0.1 * nforb
                    if nforb:
                        for v in range(N):
                            dh = min(D, (N - 1) - (F & inc[v]).bit_count())
                            if dh < dhi[v]: dhi[v] = dh
                        ch = True
                        while ch:
                            ch = False
                            for u, v in ge:
                                if dhi[v] > dhi[u]: dhi[v] = dhi[u]; ch = True
                                if dlo[u] < dlo[v]: dlo[u] = dlo[v]; ch = True
                        for v in range(N):
                            if dlo[v] > dhi[v]:
                                stats["leaves"] += 1; stats["deg"] += 1
                                return (fw + 1.0, 1, None)
                        sd = sum(dhi)
                        if sd < 2 * emin:
                            stats["leaves"] += 1; stats["sum"] += 1
                            return (fw + 1.0, 1, None)
                    ea = A.bit_count()
                    if use_qh and ea >= (8 if N == 8 else 10) and qh_closed(adj, sd):
                        stats["leaves"] += 1; stats["qh"] += 1
                        return (fw + 4.0, 1, None)
                    undec = full_p ^ (A | F)
                    if undec == 0:
                        stats["leaves"] += 1; stats["surv"] += 1
                        if collect_survs: survs.append(tuple(adj))
                        return (fw + 1.0, 1, None)
                    lsb = undec & -undec
                    w1, l1, c1 = dfs(A | lsb, F)
                    w2, l2, c2 = dfs(A, F | lsb)
                    w = fw + w1 + w2; l = l1 + l2
                    if not build_tree_for_split:
                        return (w, l, None)
                    # Track maximal subtrees fitting (w <= 400, l <= 100)
                    return (w, l, (c1, c2, w1, l1, w2, l2))

                w, l, tree = dfs(A, F)
                tot_w += w
                if build_tree_for_split:
                    # Count exact gen9lean.py cuts!
                    # A subtree fits iff w <= 400 and l <= 100.
                    # If root fits: 1 module. Else recurse until fitting subtrees -> each fitting subtree is 1 module, plus 1 skeleton (+ recursive splits if >90 ext leaves)!
                    def count_cuts(w, l, node, is_root=False):
                        if (not is_root) and w <= 400.0 and l <= 100:
                            return 1
                        if node is None:
                            return 1
                        c1, c2, w1, l1, w2, l2 = node
                        return count_cuts(w1, l1, c1, False) + count_cuts(w2, l2, c2, False)
                    if w <= 400.0 and l <= 100:
                        tot_mods += 1
                    else:
                        nc = count_cuts(w, l, tree, True)
                        # plus skeleton modules (1 per <=90 cuts)
                        tot_mods += nc + (nc + 89) // 90
                if stats["aborted"]: break
            if stats["aborted"]: break
        if stats["aborted"]: break
    dt = time.time() - t0
    return stats, tot_w, tot_mods, survs, dt

print("\n=== 2. Big34_8 (8v, e>=16, D<=9, 6a+2e<=78) — UNMEASURED BY PLAN ===", flush=True)
st8, w8, m8, s8, dt8 = run_big_tree(8, 16, 78, use_qh=True, order_mode="lex", collect_survs=True, build_tree_for_split=True)
print(f"  Big34_8 (lex, QH): {st8}, total_weight={w8:.1f}, gen9lean_mods={m8} ({dt8:.2f}s)")

print("\n=== 3. 9v (e>=19, D<=9): WITH invalid (3,4)-QH vs WITHOUT QH (needed for (2,5)+(1,6)!) ===", flush=True)
st9_19_qh, w9_19_qh, m9_19_qh, _, dt1 = run_big_tree(9, 19, 78, use_qh=True, order_mode="lex", build_tree_for_split=True)
print(f"  9v e>=19 WITH invalid (3,4) QH:  {st9_19_qh}, weight={w9_19_qh:.1f}, mods={m9_19_qh} ({dt1:.2f}s)")
st9_19_no, w9_19_no, m9_19_no, _, dt2 = run_big_tree(9, 19, 78, use_qh=False, order_mode="lex", node_cap=500000, build_tree_for_split=True)
print(f"  9v e>=19 WITHOUT QH (list-all!): {st9_19_no}, weight={w9_19_no:.1f}, mods={m9_19_no} ({dt2:.2f}s)")

print("\n=== 4. Big34_9 CALIBRATION (D=10 e>=20) & D=9 e>=16 EXACT MODULE COUNT & 535-SURVIVOR ANATOMY ===", flush=True)
st10_col, w10_col, m10_col, _, dt3 = run_big_tree(9, 20, 92, use_qh=True, order_mode="colex", build_tree_for_split=True)
print(f"  CALIB D=10 e>=20 (colex ~gs9e): {st10_col}, weight={w10_col:.1f}, gen9lean_mods={m10_col} ({dt3:.2f}s)")
st10_lex, w10_lex, m10_lex, _, dt4 = run_big_tree(9, 20, 92, use_qh=True, order_mode="lex", build_tree_for_split=True)
print(f"  CALIB D=10 e>=20 (lex ~exp):    {st10_lex}, weight={w10_lex:.1f}, gen9lean_mods={m10_lex} ({dt4:.2f}s)")

st9_16_lex, w9_16_lex, m9_16_lex, s9_16, dt5 = run_big_tree(9, 16, 78, use_qh=True, order_mode="lex", node_cap=400000, collect_survs=True, build_tree_for_split=True)
print(f"  Big34_9 D=9 e>=16 (lex):        {st9_16_lex}, weight={w9_16_lex:.1f}, gen9lean_mods={m9_16_lex} ({dt5:.2f}s)")
st9_16_col, w9_16_col, m9_16_col, _, dt6 = run_big_tree(9, 16, 78, use_qh=True, order_mode="colex", node_cap=400000, collect_survs=False, build_tree_for_split=True)
print(f"  Big34_9 D=9 e>=16 (colex):      {st9_16_col}, weight={w9_16_col:.1f}, gen9lean_mods={m9_16_col} ({dt6:.2f}s)")

# Anatomy of the 535 labelled survivors of Big34_9 (D=9, e>=16, lex)!
print(f"\n  Anatomy of {len(s9_16)} labelled survivors from Big34_9 (D=9, e>=16):")
n_dense = 0; n_disconn = 0; n_df_conn = 0
iso_reps = []
e_dist = Counter()
for adj in s9_16:
    G = nx.Graph(); G.add_nodes_from(range(9))
    for i in range(9):
        for j in range(i + 1, 9):
            if (adj[i] >> j) & 1: G.add_edge(i, j)
    e = G.number_of_edges()
    e_dist[e] += 1
    # Check 7-set dense (>= 18 edges on some 7-subset)
    is_dense = False
    for sub in itertools.combinations(range(9), 7):
        s_mk = sum(1 << v for v in sub)
        ec = sum((adj[v] & s_mk).bit_count() for v in sub) // 2
        if ec >= 18: is_dense = True; break
    if is_dense: n_dense += 1
    if not nx.is_connected(G): n_disconn += 1
    if (not is_dense) and nx.is_connected(G):
        n_df_conn += 1
        if not any(nx.is_isomorphic(G, H) for H in iso_reps):
            iso_reps.append(G)
print(f"    edge dist: {dict(sorted(e_dist.items()))}")
print(f"    7-set dense (>=18): {n_dense}, disconnected: {n_disconn}, dense-free & connected: {n_df_conn} -> {len(iso_reps)} unique iso classes (plan claimed 216!)")
