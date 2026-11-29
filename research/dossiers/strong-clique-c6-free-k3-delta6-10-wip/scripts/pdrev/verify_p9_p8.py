import sys, itertools
sys.dont_write_bytecode = True
from pysat.solvers import Glucose4

# =============================================================================
# 1. P8-A & P9-A checks: ex(d, P5), bipartite T2m bug check, and n=7,9,11 bounds
# =============================================================================
print("=== [1] Checking P9-A and P8-A ===")

def ex_P5_formula(d):
    q, r = divmod(d, 4)
    return 6 * q + r * (r - 1) // 2

# Brute-force check max edges of P5-free graphs on d = 1..7 vertices via SAT
def sat_has_p5free_graph(d, m_target, connected_only=False):
    # Actually for d <= 7, check if there is a P5-free graph with >= m_target edges (using sequential counter or simple)
    # Better: for d <= 6, brute force all 2^C(d,2) graphs (d=6 is 2^15 = 32768, instant!).
    # For d = 7, check via Glucose4 with CardEnc.
    if d <= 6:
        edges = [(i, j) for i in range(d) for j in range(i + 1, d)]
        best_all = 0
        best_conn = 0
        for mask in range(1 << len(edges)):
            cnt = mask.bit_count()
            if cnt <= best_all and (not connected_only or cnt <= best_conn):
                continue
            adj = [0] * d
            for idx, (u, v) in enumerate(edges):
                if (mask >> idx) & 1:
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
            # Check P5 (5 vertices, 4 edges)
            has_p5 = False
            if d >= 5:
                for p in itertools.permutations(range(d), 5):
                    if ((adj[p[0]] >> p[1]) & 1) and ((adj[p[1]] >> p[2]) & 1) and ((adj[p[2]] >> p[3]) & 1) and ((adj[p[3]] >> p[4]) & 1):
                        has_p5 = True
                        break
            if not has_p5:
                if cnt > best_all:
                    best_all = cnt
                # check connected
                vis = 1
                q = [0]
                while q:
                    x = q.pop()
                    nb = adj[x] & ~vis
                    while nb:
                        lsb = nb & -nb
                        y = lsb.bit_length() - 1
                        vis |= lsb
                        q.append(y)
                        nb ^= lsb
                if vis == (1 << d) - 1 and cnt > best_conn:
                    best_conn = cnt
        return best_all, best_conn
    return None

for d in range(1, 7):
    ba, bc = sat_has_p5free_graph(d, 0, connected_only=True)
    assert ba == ex_P5_formula(d), f"ex(d, P5) mismatch at d={d}: {ba} != {ex_P5_formula(d)}"
    if d >= 5:
        assert bc <= d, f"connected P5-free on {d} verts has {bc} > {d} edges!"
    print(f"  P5-free brute force d={d}: ex={ba} (formula={ex_P5_formula(d)}), max_connected={bc}")

# Now check bipartite T2m bound on F[N, R] avoiding N-R-N-R-N P5!
def formula_pushdown_design(d, r_sz):
    best = 0
    for q in range(r_sz + 1):
        if 3 * q > d:
            break
        s_range = [0] if q == 0 else range(3 * q, d + 1)
        for s in s_range:
            val = s + min(2, d - s) * (r_sz - q)
            if val > best:
                best = val
    return best

def formula_corrected(d, r_sz):
    if d == 0 or r_sz == 0:
        return 0
    best = 0
    for q in range(r_sz + 1):
        if 3 * q > d:
            break
        s_range = [0] if q == 0 else range(3 * q, d + 1)
        for s in s_range:
            rem_cap = 2 if (d - s) >= 2 else 1
            val = s + rem_cap * (r_sz - q)
            if val > best:
                best = val
    return best

# Verify exact true max of e(N, R) avoiding N-R-N-R-N P5 via exact SAT/MaxSAT-by-binary-search for all (d, r) with d+r<=10!
from pysat.card import CardEnc, EncType
def exact_max_bipartite_no_NRNRN_P5(d, r_sz):
    if d == 0 or r_sz == 0:
        return 0
    # variables: x(i, j) for i in 0..d-1, j in 0..r_sz-1
    vmap = {(i, j): i * r_sz + j + 1 for i in range(d) for j in range(r_sz)}
    all_vars = list(vmap.values())
    top_id = len(all_vars)
    # Build clauses forbidding w1-r1-w2-r2-w3 (distinct w1,w2,w3 in N, distinct r1,r2 in R)
    p5_clauses = []
    if d >= 3 and r_sz >= 2:
        for w2 in range(d):
            for w1 in range(d):
                if w1 == w2: continue
                for w3 in range(w1 + 1, d):
                    if w3 == w2: continue
                    for r1 in range(r_sz):
                        for r2 in range(r_sz):
                            if r1 == r2: continue
                            # w1-r1-w2-r2-w3
                            p5_clauses.append([-vmap[(w1, r1)], -vmap[(w2, r1)], -vmap[(w2, r2)], -vmap[(w3, r2)]])
    # Binary/linear search from corrected formula + 2 downwards
    hi = min(d * r_sz, formula_corrected(d, r_sz) + 2)
    for k in range(hi, -1, -1):
        s = Glucose4()
        for cl in p5_clauses:
            s.add_clause(cl)
        if k > 0:
            cnf = CardEnc.atleast(lits=all_vars, bound=k, top_id=top_id, encoding=EncType.seqcounter)
            for cl in cnf.clauses:
                s.add_clause(cl)
        sat = s.solve()
        s.delete()
        if sat:
            return k
    return 0

print("\n  Comparing PUSHDOWN_DESIGN formula vs CORRECTED formula vs EXACT SAT max for e(N, R):")
discrepancies = []
for n, tgt8 in [(7, 14), (9, 22), (11, 30)]:
    print(f"  n = {n} (D=8 target <= {tgt8}):")
    for d in range(1, n):
        r_sz = n - 1 - d
        f_pd = formula_pushdown_design(d, r_sz)
        f_corr = formula_corrected(d, r_sz)
        f_exact = exact_max_bipartite_no_NRNRN_P5(d, r_sz)
        assert f_corr == f_exact, f"Corrected formula mismatch at (d={d}, r={r_sz}): corr={f_corr}, exact={f_exact}"
        if f_pd != f_exact:
            discrepancies.append((n, d, r_sz, f_pd, f_exact))
        deg_bd = (n * d) // 2
        struct_pd = d + ex_P5_formula(d) + f_pd + r_sz * (r_sz - 1) // 2
        struct_corr = d + ex_P5_formula(d) + f_corr + r_sz * (r_sz - 1) // 2
        mark = " <-- BUG IN PD FORMULA!" if f_pd != f_exact else ""
        print(f"    d={d:2d}, |R|={r_sz:2d}: eNR pd={f_pd:2d} exact={f_exact:2d} | min(deg,struct): pd={min(deg_bd,struct_pd):2d}, exact={min(deg_bd,struct_corr):2d}{mark}")
print(f"  Total (n, d, |R|) pairs where PUSHDOWN_DESIGN T2m formula is FALSE (undercounts exact max): {len(discrepancies)}")

# Check |R|=1 P3-avoidance claims in P8-A:
# (a) n=7, d=5, |R|=1, deg_N(r) >= 4 => F[N] is P3-free (<= 2 edges) => |E| <= 12 <= 14; if deg_N(r) <= 3 => 5+6+3 = 14
# (b) n=9, d=7, |R|=1, deg_N(r) = 7 => F[N] is P3-free (<= 3 edges) => |E| <= 17 <= 22; if deg_N(r) <= 6 => 7+9+6 = 22
# Verify directly: for d=5, deg_N(r)=4, any P3 in N gives a C6 with v and r:
for d, deg_r in [(5, 4), (5, 5), (7, 7)]:
    Nr = set(range(deg_r))
    for p in itertools.permutations(range(d), 3):
        # P3 is p[0] - p[1] - p[2]
        # Can we find w1 in Nr \ {p[0],p[1],p[2]} and an endpoint p[0] or p[2] in Nr?
        ok = False
        for end in (p[0], p[2]):
            if end in Nr:
                others = Nr - set(p)
                if others:
                    ok = True
                    break
        assert ok, f"P3-avoidance FAILED for d={d}, deg_r={deg_r}, P3={p}!"
print("  P8-A |R|=1 P3-avoidance (d=5 deg_r>=4; d=7 deg_r=7): VERIFIED")

# Check P9-A (Lemma R4) arithmetic
print("  Checking P9-A (Lemma R4) exact n=11 bounds:")
r4_vals = {
    7: 7 + (3*7)//2 + 13 + 3,
    8: 8 + (3*8)//2 + 10 + 1,
    9: 9 + (3*9)//2 + 9 + 0,
    10: 10 + (3*10)//2 + 0 + 0,
}
assert all(v <= 33 for v in r4_vals.values())
h_prime = [0, 3, 10, 17, 26, 33]
for a in range(6):
    for b in range(6 - a):
        assert h_prime[a] + h_prime[b] <= h_prime[a + b]
h_dprime = [0, 3, 10, 14, 22, 30]
for a in range(6):
    for b in range(6 - a):
        assert h_dprime[a] + h_dprime[b] <= h_dprime[a + b]
print(f"  P9-A values {r4_vals} <= 33, h' & h'' superadditivity: VERIFIED")

# =============================================================================
# 2. P9-B and P8-B: 5-vertex graphs with |E| >= 7 and ExtR3
# =============================================================================
print("\n=== [2] Checking P9-B (Lemma R3) and P8-B (ExtR3 + last two 7-edge graphs) ===")
edges5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
perms5 = list(itertools.permutations(range(5)))
seen5 = set()
canon5_ge7 = []
for mask in range(1 << 10):
    if mask.bit_count() < 7:
        continue
    es = [edges5[idx] for idx in range(10) if (mask >> idx) & 1]
    adj_set = set(es) | set((v, u) for u, v in es)
    best = min(
        sum((1 << idx) for idx, (u, v) in enumerate(edges5) if (p[u], p[v]) in adj_set)
        for p in perms5
    )
    if best not in seen5:
        seen5.add(best)
        canon5_ge7.append((best, [edges5[idx] for idx in range(10) if (best >> idx) & 1]))

print(f"  Total non-isomorphic 5-vertex graphs with |E| >= 7: {len(canon5_ge7)}")
assert len(canon5_ge7) == 8

ext_r3_killed = 0
ext_r3_surv = []
for mask, es in canon5_ge7:
    adj = [set() for _ in range(5)]
    for u, v in es:
        adj[u].add(v); adj[v].add(u)
    degs = sorted(len(a) for a in adj)
    # P5 pairs (u, v)
    has_p5 = set()
    for u in range(5):
        for v in range(u + 1, 5):
            rem = [x for x in range(5) if x != u and x != v]
            if any(p[0] in adj[u] and p[1] in adj[p[0]] and p[2] in adj[p[1]] and v in adj[p[2]] for p in itertools.permutations(rem)):
                has_p5.add((u, v))
    # P4 pairs (a, b)
    has_p4 = set()
    for a in range(5):
        for b in range(5):
            if a == b: continue
            rem = [x for x in range(5) if x != a and x != b]
            if any(p1 in adj[a] and p2 in adj[p1] and b in adj[p2] for p1, p2 in itertools.permutations(rem, 2)):
                has_p4.add((a, b))
    # Valid single-vertex neighborhoods in C0 (no P5 pair inside)
    valid_S = []
    for k in range(6):
        for sub in itertools.combinations(range(5), k):
            if all((u, v) not in has_p5 for u, v in itertools.combinations(sub, 2)):
                valid_S.append(frozenset(sub))
    max_S = max(len(s) for s in valid_S)
    # Valid external edge pairs (Su, Sw)
    surv_pairs = []
    for Su in valid_S:
        for Sw in valid_S:
            if any(a != b and (a, b) in has_p4 for a in Su for b in Sw):
                continue
            uncov = set(range(5)) - (Su | Sw)
            if all(v not in adj[u] for u, v in itertools.combinations(uncov, 2)):
                surv_pairs.append((sorted(Su), sorted(Sw)))
    # Check alpha
    alpha = max(k for k in range(1, 6) if any(all(v not in adj[u] for u, v in itertools.combinations(sub, 2)) for sub in itertools.combinations(range(5), k)))
    print(f"    |E|={len(es):2d}, degs={degs}, P5_pairs={len(has_p5):2d}/10, alpha={alpha}, max|S_v|={max_S}, surv_(Su,Sw)={len(surv_pairs)}")
    if len(surv_pairs) == 0:
        ext_r3_killed += 1
    else:
        ext_r3_surv.append((len(es), degs, max_S, len(surv_pairs)))
assert ext_r3_killed == 6
assert len(ext_r3_surv) == 2
print(f"  ExtR3 kills {ext_r3_killed}/8 graphs; 2 survivors: {ext_r3_surv}")

# =============================================================================
# 3. P9-C and P8-C: ALL 64 labeled 4-vertex graphs for |U|=4, |E(C0)| <= 2
# =============================================================================
print("\n=== [3] Checking P9-C (D=9) and P8-C (D=8) across ALL 64 labeled 4-vertex graphs ===")
edges4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
def enum_e(k, max_sum):
    if k == 1:
        for x in range(max_sum + 1):
            yield (x,)
        return
    for x in range(max_sum + 1):
        for rest in enum_e(k - 1, max_sum - x):
            yield (x,) + rest

for D in (9, 8):
    surv_p3weak = 0
    surv_m2 = 0
    min_ce_center_fails_d9 = 0
    max_dc_center_fails_d9 = 0
    for eC0 in (0, 1, 2):
        budget = 9 + eC0 - D
        c_max = 0 if eC0 == 0 else (2 if eC0 == 1 else 3)
        for mask in range(1 << 6):
            mU = mask.bit_count()
            if mU > budget:
                continue
            adj = [set() for _ in range(4)]
            es = []
            for idx, (u, v) in enumerate(edges4):
                if (mask >> idx) & 1:
                    adj[u].add(v); adj[v].add(u); es.append((u, v))
            deg = [len(adj[i]) for i in range(4)]
            dbar = [3 - deg[i] for i in range(4)]
            B = [i for i in range(4) if dbar[i] >= 2]
            cp3 = [(c, a, b) for c in range(4) for a, b in itertools.combinations([x for x in range(4) if x != c and x not in adj[c]], 2)]
            ctris = [(a, b, c) for a, b, c in itertools.combinations(range(4), 3) if b not in adj[a] and c not in adj[a] and c not in adj[b]]
            p3u = [(u, a, w, b) for u in range(4) for a in range(4) if a != u and a not in adj[u]
                   for b in range(a + 1, 4) if b != u and b not in adj[u]
                   for w in range(4) if w not in (u, a, b) and a in adj[w] and b in adj[w]]
            twok2 = []
            for (a1, b1) in es:
                for (a2, b2) in es:
                    if len({a1, b1, a2, b2}) == 4:
                        for (x1, y1, x2, y2) in [(a1, b1, a2, b2), (a1, b1, b2, a2)]:
                            if x2 not in adj[x1] and y2 not in adj[y1]:
                                twok2.append((x1, y1, x2, y2))
            for e in enum_e(4, budget - mU):
                for cvec in itertools.product(range(c_max + 1), repeat=4):
                    g = [deg[i] + cvec[i] + e[i] for i in range(4)]
                    def lb(u, v): return D - max(g[u], g[v]) - 1
                    k_p3w = any(
                        lb(c, a) + lb(c, b) - (D - deg[c] - cvec[c]) >= 1
                        and min(lb(c, a), lb(c, b)) >= 2
                        and max(lb(c, a), lb(c, b)) >= 3
                        for c, a, b in cp3
                    )
                    if not k_p3w:
                        surv_p3weak += 1
                    # Test PUSHDOWN_DESIGN's claimed "min-(c_x + e_x) center c in B" at D=9
                    if D == 9:
                        min_ce = min(cvec[i] + e[i] for i in B)
                        c_bad = any(
                            not any(
                                lb(c, a) + lb(c, b) - (D - deg[c] - cvec[c]) >= 1
                                and min(lb(c, a), lb(c, b)) >= 2
                                and max(lb(c, a), lb(c, b)) >= 3
                                for a, b in itertools.combinations([x for x in range(4) if x != c and x not in adj[c]], 2)
                            )
                            for c in B if cvec[c] + e[c] == min_ce
                        )
                        if c_bad:
                            min_ce_center_fails_d9 += 1
                        # Test alternative algebraic rule: pick c in B minimizing e_c, breaking ties by MAXIMIZING d_c + c_c!
                        min_eB = min(e[i] for i in B)
                        cands = [i for i in B if e[i] == min_eB]
                        max_dc = max(deg[i] + cvec[i] for i in cands)
                        c_alt_bad = any(
                            not any(
                                lb(c, a) + lb(c, b) - (D - deg[c] - cvec[c]) >= 1
                                and min(lb(c, a), lb(c, b)) >= 2
                                and max(lb(c, a), lb(c, b)) >= 3
                                for a, b in itertools.combinations([x for x in range(4) if x != c and x not in adj[c]], 2)
                            )
                            for c in cands if deg[c] + cvec[c] == max_dc
                        )
                        if c_alt_bad:
                            max_dc_center_fails_d9 += 1
                    k_m2 = k_p3w
                    if not k_m2:
                        k_m2 = any(min(lb(u, a), lb(u, b)) >= 1 and max(lb(u, a), lb(u, b)) >= 2 for u, a, w, b in p3u)
                    if not k_m2:
                        k_m2 = any(min(lb(x1, x2), lb(y1, y2)) >= 1 and max(lb(x1, x2), lb(y1, y2)) >= 2 for x1, y1, x2, y2 in twok2)
                    if not k_m2:
                        k_m2 = any(sorted([lb(a, b), lb(b, c), lb(a, c)])[0] >= 1 and sorted([lb(a, b), lb(b, c), lb(a, c)])[1] >= 2 and sorted([lb(a, b), lb(b, c), lb(a, c)])[2] >= 3 for a, b, c in ctris)
                    if not k_m2:
                        surv_m2 += 1
    print(f"  |U|=4 D={D}: ALL-labeled survivors: P3_weak_only={surv_p3weak}, M2={surv_m2}")
    if D == 9:
        print(f"    D=9 center-selection test: min-(c_x+e_x) FAILS on {min_ce_center_fails_d9} labeled tuples! (min-e_c then max-(d_c+c_c) FAILS on {max_dc_center_fails_d9}!)")

# =============================================================================
# 4. P9-D and P8-D: ALL 1024 labeled 5-vertex graphs at D=9, 8, 7
# =============================================================================
print("\n=== [4] Checking P9-D (D=9) and P8-D (D=8, 7) across ALL 1024 labeled 5-vertex graphs ===")
surv_m1 = {9: 0, 8: 0, 7: 0}
surv_m2 = {9: 0, 8: 0, 7: 0}
surv_m1_d9_graphs = set()
for mask in range(1 << 10):
    mG = 10 - mask.bit_count()
    if mG == 0:
        continue
    adj = [set() for _ in range(5)]
    es = []
    for idx, (u, v) in enumerate(edges5):
        if (mask >> idx) & 1:
            adj[u].add(v); adj[v].add(u); es.append((u, v))
    deg = [len(adj[i]) for i in range(5)]
    # Precompute patterns
    ham_ne = []
    for u in range(5):
        for v in range(u + 1, 5):
            if v not in adj[u]:
                rem = [x for x in range(5) if x != u and x != v]
                if any(p[0] in adj[u] and p[1] in adj[p[0]] and p[2] in adj[p[1]] and v in adj[p[2]] for p in itertools.permutations(rem)):
                    ham_ne.append((u, v))
    cp3 = [(c, a, b) for c in range(5) for a, b in itertools.combinations([x for x in range(5) if x != c and x not in adj[c]], 2)]
    ctris = [(a, b, c) for a, b, c in itertools.combinations(range(5), 3) if b not in adj[a] and c not in adj[a] and c not in adj[b]]
    p3u = [(u, a, w, b) for u in range(5) for a in range(5) if a != u and a not in adj[u]
           for b in range(a + 1, 5) if b != u and b not in adj[u]
           for w in range(5) if w not in (u, a, b) and a in adj[w] and b in adj[w]]
    twok2 = []
    for (a1, b1) in es:
        for (a2, b2) in es:
            if len({a1, b1, a2, b2}) == 4:
                for (x1, y1, x2, y2) in [(a1, b1, a2, b2), (a1, b1, b2, a2)]:
                    if x2 not in adj[x1] and y2 not in adj[y1]:
                        twok2.append((x1, y1, x2, y2))
    for e in enum_e(5, mG - 1):
        f = [deg[i] + e[i] for i in range(5)]
        for D in (9, 8, 7):
            def lb(u, v): return D - max(f[u], f[v]) - 1
            k1 = any(lb(u, v) >= 1 for u, v in ham_ne)
            if not k1:
                k1 = any(
                    lb(c, a) + lb(c, b) - (D - deg[c]) >= 1
                    and min(lb(c, a), lb(c, b)) >= 2
                    and max(lb(c, a), lb(c, b)) >= 3
                    for c, a, b in cp3
                )
            if not k1:
                surv_m1[D] += 1
                if D == 9:
                    surv_m1_d9_graphs.add((tuple(sorted(deg)), tuple(sorted(e))))
            k2 = k1
            if not k2:
                k2 = any(min(lb(u, a), lb(u, b)) >= 1 and max(lb(u, a), lb(u, b)) >= 2 for u, a, w, b in p3u)
            if not k2:
                k2 = any(min(lb(x1, x2), lb(y1, y2)) >= 1 and max(lb(x1, x2), lb(y1, y2)) >= 2 for x1, y1, x2, y2 in twok2)
            if not k2:
                k2 = any(sorted([lb(a, b), lb(b, c), lb(a, c)])[0] >= 1 and sorted([lb(a, b), lb(b, c), lb(a, c)])[1] >= 2 and sorted([lb(a, b), lb(b, c), lb(a, c)])[2] >= 3 for a, b, c in ctris)
            if not k2:
                surv_m2[D] += 1

for D in (9, 8, 7):
    print(f"  |U|=5 D={D}: ALL-labeled (205,184 tuples): M1(Ham+P3w) surv={surv_m1[D]}, M2_p3weak surv={surv_m2[D]}")
print(f"  D=9 M1 survivor signatures (sorted deg, sorted e): {surv_m1_d9_graphs}")
