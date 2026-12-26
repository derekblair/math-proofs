import sys, itertools
sys.dont_write_bytecode = True

# 1. Corrected max_e_NR and exact C6-free bounds for n=7,9,11
def ex_P5(d):
    q, r = divmod(d, 4)
    return 6 * q + r * (r - 1) // 2

def max_e_NR_fixed(d, r_sz):
    best = 0
    for q in range(r_sz + 1):
        if 3 * q > d:
            break
        s_range = [0] if q == 0 else range(3 * q, d + 1)
        for s in s_range:
            rem_N = d - s
            rem_R = r_sz - q
            cap2 = min(2, rem_N)
            val = s + cap2 * rem_R
            if val > best:
                best = val
    return best

print("=== Fixed elementary C6-free edge bounds (ex(d,P5) + T2m on (N,R)) ===")
for n, tgt8, tgt7 in [(7, 14, 11), (9, 22, 18), (11, 30, 25)]:
    mx = 0
    fails8 = []
    for d in range(1, n):
        r_sz = n - 1 - d
        deg_bd = (n * d) // 2
        nr_bd = max_e_NR_fixed(d, r_sz)
        r_bd = r_sz * (r_sz - 1) // 2
        struct_bd = d + ex_P5(d) + nr_bd + r_bd
        m = min(deg_bd, struct_bd)
        mx = max(mx, m)
        if m > tgt8:
            fails8.append((d, deg_bd, struct_bd, d, ex_P5(d), nr_bd, r_bd))
    print(f"n={n:2d}: max_bd={mx:2d} (D=8 needs <={tgt8}, D=7 needs <={tgt7}), fails_for_D8={fails8}")

# 2. Check ALL 5-vertex graphs with 7 or 8 edges for |U|=3 at D=8!
def all_canonical_graphs(n):
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    seen = set()
    canon = []
    perms = list(itertools.permutations(range(n)))
    for mask in range(1 << len(edges)):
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
print("\n=== All 5-vertex graphs with |E| >= 7 (for |U|=3 at D=8,9) ===")
for gi, (mask, es) in enumerate(g5):
    if len(es) < 7: continue
    adj = [set() for _ in range(5)]
    for u, v in es: adj[u].add(v); adj[v].add(u)
    degs = sorted(len(a) for a in adj)
    # Check which pairs (u,v) have a Hamiltonian path P5 in C0
    non_hp = []
    for u in range(5):
        for v in range(u+1, 5):
            rem = [x for x in range(5) if x != u and x != v]
            ok = any(p[0] in adj[u] and p[1] in adj[p[0]] and p[2] in adj[p[1]] and v in adj[p[2]] for p in itertools.permutations(rem))
            if not ok: non_hp.append((u, v))
    # Independence number alpha(C0)
    alpha = 1
    for k in range(2, 6):
        if any(all(v not in adj[u] for u, v in itertools.combinations(sub, 2)) for sub in itertools.combinations(range(5), k)):
            alpha = k
    # Max subset A of V(C0) with NO pair in A having a Ham P5 in C0 (i.e. max nbrhd size in C0 of any external vertex v!)
    max_ext_nbr = 0
    ext_nbr_sets = []
    for k in range(1, 6):
        for sub in itertools.combinations(range(5), k):
            if all((u, v) in non_hp for u, v in itertools.combinations(sub, 2)):
                if k > max_ext_nbr:
                    max_ext_nbr = k; ext_nbr_sets = [sub]
                elif k == max_ext_nbr:
                    ext_nbr_sets.append(sub)
    # Also check: can ANY external edge uw (u,w not in C0) be strongly adjacent to ALL edges of C0?
    # u sees S_u (no Ham P5 pair inside S_u), w sees S_w (no Ham P5 pair inside S_w),
    # AND no pair (a in S_u, b in S_w, a!=b) can have a P4 in C0? Wait: u-a-p1-p2-b-w-u is a C6 if C0 has a P4 from a to b!
    # Check ALL pairs of valid (S_u, S_w) such that:
    # (1) no u-v in S_u has P5 in C0; no u-v in S_w has P5 in C0;
    # (2) no a in S_u, b in S_w (a!=b) has a P4 (4 vertices, 3 edges) in C0!
    # (3) V(C0) \ (S_u u S_w) is an independent set in C0 (so uw is strongly adj to all edges of C0)!
    has_p4 = set()
    for a in range(5):
        for b in range(5):
            if a == b: continue
            rem = [x for x in range(5) if x != a and x != b]
            for p1, p2 in itertools.permutations(rem, 2):
                if p1 in adj[a] and p2 in adj[p1] and b in adj[p2]:
                    has_p4.add((a, b)); break
    valid_S = []
    for k in range(6):
        for sub in itertools.combinations(range(5), k):
            if all((u, v) in non_hp for u, v in itertools.combinations(sub, 2)):
                valid_S.append(frozenset(sub))
    surv_ext_edge = []
    for Su in valid_S:
        for Sw in valid_S:
            # check condition (2)
            bad_p4 = any(a != b and (a, b) in has_p4 for a in Su for b in Sw)
            if bad_p4: continue
            # check condition (3): every edge of C0 hits Su u Sw
            uncov = set(range(5)) - (Su | Sw)
            if all(v not in adj[u] for u, v in itertools.combinations(uncov, 2)):
                surv_ext_edge.append((sorted(Su), sorted(Sw)))
    print(f"  |E|={len(es):2d} degs={degs} es={es} non_hp={len(non_hp)} alpha={alpha} max_ext_nbr={max_ext_nbr} surv_ext_edge_pairs={len(surv_ext_edge)} (sample={surv_ext_edge[:2]})")

# 3. Check |U|=4 for |E(C0)| in {0, 1, 2} at D=10, 9, 8, 7!
g4 = all_canonical_graphs(4)
print(f"\n=== |U|=4 check across all {len(g4)} canonical 4-vertex graphs ===")
def enum_e4(max_sum):
    for a in range(max_sum + 1):
        for b in range(max_sum - a + 1):
            for c in range(max_sum - a - b + 1):
                for d in range(max_sum - a - b - c + 1):
                    yield (a, b, c, d)

for D in (10, 9, 8, 7):
    tot_surv = {0: 0, 1: 0, 2: 0}
    tot_surv_all = 0
    for eC0 in (0, 1, 2):
        # max_c_per_vertex: 0 if eC0==0 (C0 empty), 2 if eC0==1 (K2), 3 if eC0==2 (P3)
        c_max = 0 if eC0 == 0 else (2 if eC0 == 1 else 3)
        budget = 9 + eC0 - D  # |E(G[U])| + m_ex + e <= 9 + |E(C0)| - D
        if budget < 0: continue
        for gi, (mask, es) in enumerate(g4):
            mU = len(es)
            if mU > budget: continue
            adj = [set() for _ in range(4)]
            for u, v in es: adj[u].add(v); adj[v].add(u)
            deg = [len(adj[i]) for i in range(4)]
            rem_e = budget - mU
            # Precompute patterns on U (4 vertices)
            cp3 = [(c, a, b) for c in range(4) for a, b in itertools.combinations([x for x in range(4) if x != c and x not in adj[c]], 2)]
            ctris = [(a, b, c) for a, b, c in itertools.combinations(range(4), 3) if b not in adj[a] and c not in adj[a] and c not in adj[b]]
            p3u = []
            for u in range(4):
                for a in range(4):
                    if a == u or a in adj[u]: continue
                    for b in range(a+1, 4):
                        if b == u or b in adj[u]: continue
                        for w in range(4):
                            if w in (u,a,b): continue
                            if a in adj[w] and b in adj[w]: p3u.append((u,a,w,b))
            twok2 = []
            for (a1, b1) in es:
                for (a2, b2) in es:
                    if len({a1,b1,a2,b2}) == 4:
                        for (x1,y1,x2,y2) in [(a1,b1,a2,b2),(a1,b1,b2,a2)]:
                            if x2 not in adj[x1] and y2 not in adj[y1]: twok2.append((x1,y1,x2,y2))
            for e in enum_e4(rem_e):
                for cvec in itertools.product(range(c_max + 1), repeat=4):
                    g = [deg[i] + cvec[i] + e[i] for i in range(4)]
                    def lb(u, v): return D - max(g[u], g[v]) - 1
                    killed = False
                    for c, a, b in cp3:
                        lca, lcb = lb(c, a), lb(c, b)
                        l3 = lca + lcb - (D - deg[c] - cvec[c])
                        if l3 >= 1 and min(lca, lcb) >= 2 and max(lca, lcb) >= 3:
                            killed = True; break
                    if not killed:
                        for u, a, w, b in p3u:
                            if min(lb(u,a), lb(u,b)) >= 1 and max(lb(u,a), lb(u,b)) >= 2:
                                killed = True; break
                    if not killed:
                        for x1, y1, x2, y2 in twok2:
                            if min(lb(x1,x2), lb(y1,y2)) >= 1 and max(lb(x1,x2), lb(y1,y2)) >= 2:
                                killed = True; break
                    if not killed:
                        for a, b, c in ctris:
                            ls = sorted([lb(a,b), lb(b,c), lb(a,c)])
                            if ls[0] >= 1 and ls[1] >= 2 and ls[2] >= 3:
                                killed = True; break
                    if not killed:
                        tot_surv[eC0] += 1
                        tot_surv_all += 1
    print(f"  |U|=4 D={D:2d}: survivors by |E(C0)|=(0,1,2): {tot_surv}, total={tot_surv_all}")
