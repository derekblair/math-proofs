import sys, itertools
sys.dont_write_bytecode = True

# 1. Verify n=11, d=5 (|N|=5, |R|=5): for EVERY ExtR3-free 5-vertex graph R with |E(R)| in {6, 7},
#    compute max e(N, R) avoiding C6s:
#      (a) v - w1 - r1 - r2 - r3 - w2 - v  (P3 r1-r2-r3 in R with distinct w1 in N(r1), w2 in N(r3))
#      (b) v - w1 - r1 - w2 - r2 - w3 - v  (T2m in (N, R))
#    Check 5 + 4 + max_eNR + |E(R)| <= 25!
def all_canonical_graphs(n):
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    seen = set(); canon = []
    perms = list(itertools.permutations(range(n)))
    for mask in range(1 << len(edges)):
        adj_set = set()
        for idx, (u, v) in enumerate(edges):
            if (mask >> idx) & 1: adj_set.add((u, v)); adj_set.add((v, u))
        best = None
        for p in perms:
            m2 = 0
            for idx, (u, v) in enumerate(edges):
                if (p[u], p[v]) in adj_set: m2 |= (1 << idx)
            if best is None or m2 < best: best = m2
        if best not in seen:
            seen.add(best)
            canon.append((best, [edges[idx] for idx in range(len(edges)) if (best >> idx) & 1]))
    return canon

g5 = all_canonical_graphs(5)
print("=== Checking n=11, d=5, |R|=5 for all ExtR3-free R with |E(R)| in {6, 7} ===")
# Note: in our bound, deg(r) <= d = 5, so deg_N(r) <= 5 - deg_R(r)!
for mask, es in g5:
    m = len(es)
    if m not in (6, 7): continue
    adj = [set() for _ in range(5)]
    for u, v in es: adj[u].add(v); adj[v].add(u)
    degs = sorted(len(a) for a in adj)
    if m == 7 and degs not in ([2, 2, 2, 4, 4], [1, 3, 3, 3, 4]):
        continue  # forbidden by ExtR3
    # Find all pairs (r1, r3) connected by a P3 in R
    p3_pairs = set()
    for r2 in range(5):
        for r1, r3 in itertools.combinations(sorted(adj[r2]), 2):
            p3_pairs.add((r1, r3)); p3_pairs.add((r3, r1))
    # Max e(N, R) over all assignments of subsets S_r <= {0..4} with |S_r| <= 5 - deg_R(r)
    # avoiding:
    # (a) for (r1, r3) in p3_pairs: not (|S_r1|>=1 and |S_r3|>=1 and |S_r1 u S_r3|>=2)
    # (b) for r1 != r2: not (S_r1 n S_r2 != empty and |S_r1|>=2 and |S_r2|>=2 and |S_r1 u S_r2|>=3)
    # Also remember deg_G(w) <= 5 for w in N (already adj to v -> deg_R(w) <= 4)
    # Use quick branch-and-bound on subsets of size <= 5 - deg_R(r)
    subs_by_cap = {c: [m_ for m_ in range(32) if bin(m_).count("1") <= c] for c in range(6)}
    pop = [bin(m_).count("1") for m_ in range(32)]
    caps = [5 - len(adj[r]) for r in range(5)]
    # Quick exact DFS over r = 0..4 (pruning by upper bound)
    best_e = [0]
    order = sorted(range(5), key=lambda r: caps[r])
    rem_max = [0]*6
    for i in range(4, -1, -1):
        rem_max[i] = rem_max[i+1] + caps[order[i]]
    chosen = [0]*5
    def dfs(idx, cur_sum):
        if cur_sum + rem_max[idx] <= best_e[0]: return
        if idx == 5:
            best_e[0] = cur_sum; return
        r = order[idx]
        cands = sorted(subs_by_cap[caps[r]], key=lambda x: -pop[x])
        for m_ in cands:
            if cur_sum + pop[m_] + rem_max[idx+1] <= best_e[0]: break
            ok = True
            for j in range(idx):
                r0 = order[j]; m0 = chosen[r0]
                if (r, r0) in p3_pairs:
                    if m_ and m0 and pop[m_ | m0] >= 2:
                        ok = False; break
                if (m_ & m0) and pop[m_] >= 2 and pop[m0] >= 2 and pop[m_ | m0] >= 3:
                    ok = False; break
            if not ok: continue
            chosen[r] = m_
            dfs(idx + 1, cur_sum + pop[m_])
    dfs(0, 0)
    tot = 5 + 4 + best_e[0] + m
    print(f"  |E(R)|={m} degs={degs}: max_eNR={best_e[0]:2d}, 5+4+eNR+|E(R)|={tot:2d} ({'OK <=25' if tot<=25 else 'FAIL'})")
