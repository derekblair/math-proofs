import sys, itertools
sys.dont_write_bytecode = True

# 1. Verify ex(d, P5) = 6*(d//4) + C(d%4, 2) for d <= 10 and check our n=7,9,11 C6-free bounds
def ex_P5(d):
    q, r = divmod(d, 4)
    return 6 * q + r * (r - 1) // 2

def max_e_NR(d, r_sz):
    """
    Max edges between N (size d) and R (size r_sz) avoiding P5 starting and ending in N
    (i.e., r1, r2 in R with common nbr in N and |N(r1)|>=2, |N(r2)|>=2, |N(r1)uN(r2)|>=3).
    """
    best = 0
    # q = number of vertices in R with deg_N >= 3
    for q in range(r_sz + 1):
        # sum s of their degrees in N: at least 3*q, at most d
        if 3 * q > d:
            break
        for s in range(3 * q, d + 1):
            rem_N = d - s
            rem_R = r_sz - q
            # Each remaining vertex in R can have deg_N <= 2 if rem_N >= 2, else <= rem_N (<=1)
            cap2 = min(2, rem_N)
            val = s + cap2 * rem_R
            if val > best:
                best = val
    return best

print("=== Elementary C6-free edge bounds using ex(d, P5) + T2m on (N, R) ===")
for n in (7, 9, 11):
    print(f"n = {n}:")
    for d in range(1, n):
        r_sz = n - 1 - d
        deg_bd = (n * d) // 2
        nr_bd = max_e_NR(d, r_sz)
        r_bd = r_sz * (r_sz - 1) // 2
        struct_bd = d + ex_P5(d) + nr_bd + r_bd
        print(f"  d={d:2d} (|R|={r_sz}): floor(nd/2)={deg_bd:2d}, d+ex(d,P5)+eNR+C(|R|,2)={d}+{ex_P5(d)}+{nr_bd}+{r_bd}={struct_bd:2d}, min={min(deg_bd, struct_bd):2d}")

# 2. Check PROOF_1A Theorem 7.5 (|U|=5) exact slack margin M_a + M_b - d_c across ALL 205,184 (G[U], e) tuples!
# Wait: let's iterate over canonical 5-vertex graphs (34 graphs) for speed, and check BOTH:
#   (a) PROOF_1A's exact Lemma 7.3 + Theorem 7.5 (min-e_c center c in B, P3_weak)
#   (b) All pairs/centers P3_weak + Ore/Ham-path + P3+u + 2K2 + comp_tri
def all_canonical_graphs(n):
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    seen = set()
    canon = []
    perms = list(itertools.permutations(range(n)))
    for mask in range(1 << len(edges)):
        # compute canonical bitmask
        adj_set = set()
        for idx, (u, v) in enumerate(edges):
            if (mask >> idx) & 1:
                adj_set.add((u, v)); adj_set.add((v, u))
        best = None
        for p in perms:
            m2 = 0
            for idx, (u, v) in enumerate(edges):
                if (p[u], p[v]) in adj_set:
                    m2 |= (1 << idx)
            if best is None or m2 < best:
                best = m2
        if best not in seen:
            seen.add(best)
            es = [edges[idx] for idx in range(len(edges)) if (best >> idx) & 1]
            canon.append((best, es))
    return canon

g5 = all_canonical_graphs(5)
print(f"\n=== |U|=5 check across all {len(g5)} canonical 5-vertex graphs ===")
# Check Theorem 7.5 exact bound M_a + M_b - d_c for all (G[U], e) with m_G >= 1, sum(e) <= m_G - 1
def enum_e(n, max_sum):
    if n == 1:
        for x in range(max_sum + 1):
            yield (x,)
    else:
        for x in range(max_sum + 1):
            for rest in enum_e(n - 1, max_sum - x):
                yield (x,) + rest

def check_u5_proof1a_thresholds():
    max_val_7B = -999
    worst_7B = []
    surv_pure_p3weak = {D: [] for D in (10, 9, 8, 7, 6)}
    surv_full_m2 = {D: [] for D in (10, 9, 8, 7, 6)}
    for gi, (mask, es) in enumerate(g5):
        adj = [set() for _ in range(5)]
        for u, v in es: adj[u].add(v); adj[v].add(u)
        mG = 10 - len(es)
        if mG == 0: continue
        deg = [len(adj[i]) for i in range(5)]
        cbar = [4 - deg[i] for i in range(5)]
        B = [i for i in range(5) if cbar[i] >= 2]
        # Precompute Ham u-v paths for non-edges uv
        ham_ne = []
        for u in range(5):
            for v in range(u+1, 5):
                if v not in adj[u]:
                    # check if Ham path from u to v exists in G[U]
                    rem = [x for x in range(5) if x != u and x != v]
                    ok = False
                    for p in itertools.permutations(rem):
                        if p[0] in adj[u] and p[1] in adj[p[0]] and p[2] in adj[p[1]] and v in adj[p[2]]:
                            ok = True; break
                    if ok: ham_ne.append((u, v))
        # Precompute P3+u patterns: (u, a, w, b) where a-w-b in G[U], u non-adj to a,b
        p3u = []
        for u in range(5):
            for a in range(5):
                if a == u or a in adj[u]: continue
                for b in range(a+1, 5):
                    if b == u or b in adj[u]: continue
                    for w in range(5):
                        if w in (u, a, b): continue
                        if a in adj[w] and b in adj[w]:
                            p3u.append((u, a, w, b))
        # Precompute 2K2 patterns: edges (a1,b1) and (a2,b2) disjoint in G[U], non-edges (a1,a2) and (b1,b2)
        twok2 = []
        for (a1, b1) in es:
            for (a2, b2) in es:
                if len({a1, b1, a2, b2}) == 4:
                    for (x1, y1, x2, y2) in [(a1,b1,a2,b2), (a1,b1,b2,a2)]:
                        if x2 not in adj[x1] and y2 not in adj[y1]:
                            twok2.append((x1, y1, x2, y2))
        # Precompute complement triangles (a, b, c)
        ctris = []
        for a, b, c in itertools.combinations(range(5), 3):
            if b not in adj[a] and c not in adj[a] and c not in adj[b]:
                ctris.append((a, b, c))
        # Precompute complement P3 (c; a, b)
        cp3 = []
        for c in range(5):
            nonn = [x for x in range(5) if x != c and x not in adj[c]]
            for a, b in itertools.combinations(nonn, 2):
                cp3.append((c, a, b))

        for e in enum_e(5, mG - 1):
            f = [deg[i] + e[i] for i in range(5)]
            # Check PROOF_1A Theorem 7.5 exact formula (B != empty)
            if B:
                # min e_c in B
                min_ec = min(e[i] for i in B)
                for c in B:
                    if e[c] != min_ec: continue
                    N = [x for x in range(5) if x != c and x not in adj[c]]
                    N.sort(key=lambda x: f[x])
                    a, b = N[0], N[1]
                    val = max(f[c], f[a]) + max(f[c], f[b]) - deg[c]
                    if val > max_val_7B:
                        max_val_7B = val
                        worst_7B = [(gi, es, e, c, a, b, val)]
                    elif val == max_val_7B and len(worst_7B) < 5:
                        worst_7B.append((gi, es, e, c, a, b, val))

            # Check for each Delta in (10, 9, 8, 7, 6)
            for D in (10, 9, 8, 7, 6):
                # Pairwise lower bound |S_u n S_v| >= D - max(f[u], f[v]) - 1
                def lb(u, v): return D - max(f[u], f[v]) - 1
                killed_m1 = False
                # Ham path
                for u, v in ham_ne:
                    if lb(u, v) >= 1: killed_m1 = True; break
                if not killed_m1:
                    # Any P3_weak
                    for c, a, b in cp3:
                        lca, lcb = lb(c, a), lb(c, b)
                        l3 = lca + lcb - (D - deg[c])
                        if l3 >= 1 and min(lca, lcb) >= 2 and max(lca, lcb) >= 3:
                            killed_m1 = True; break
                if not killed_m1:
                    surv_pure_p3weak[D].append((gi, es, e))
                killed_m2 = killed_m1
                if not killed_m2:
                    # P3+u
                    for u, a, w, b in p3u:
                        la, lb_ = lb(u, a), lb(u, b)
                        if min(la, lb_) >= 1 and max(la, lb_) >= 2:
                            killed_m2 = True; break
                if not killed_m2:
                    # 2K2
                    for x1, y1, x2, y2 in twok2:
                        l1, l2 = lb(x1, x2), lb(y1, y2)
                        if min(l1, l2) >= 1 and max(l1, l2) >= 2:
                            killed_m2 = True; break
                if not killed_m2:
                    # comp_tri
                    for a, b, c in ctris:
                        ls = sorted([lb(a, b), lb(b, c), lb(a, c)])
                        if ls[0] >= 1 and ls[1] >= 2 and ls[2] >= 3:
                            killed_m2 = True; break
                if not killed_m2:
                    surv_full_m2[D].append((gi, es, e))

    print(f"PROOF_1A Theorem 7.5 exact max(M_a + M_b - d_c) = {max_val_7B} (so Lemma 7.3 needs D >= {max_val_7B + 3}!)")
    for w in worst_7B:
        print("  worst 7B:", w)
    for D in (10, 9, 8, 7, 6):
        print(f"  |U|=5 D={D:2d}: pure(Ham+P3_weak) survivors={len(surv_pure_p3weak[D]):3d}, full(M2_p3weak) survivors={len(surv_full_m2[D]):3d}")
        if D == 6:
            for item in surv_full_m2[D]:
                print("    D=6 M2 survivor:", item)

check_u5_proof1a_thresholds()
