import sys, itertools
sys.dont_write_bytecode = True

# Count exact canonical tuples for |U|=4 at D=9, 8, 7 (for Lean formalization cost!)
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

def enum_e4(max_sum):
    for a in range(max_sum + 1):
        for b in range(max_sum - a + 1):
            for c in range(max_sum - a - b + 1):
                for d in range(max_sum - a - b - c + 1):
                    yield (a, b, c, d)

g4 = all_canonical_graphs(4)
for D in (10, 9, 8, 7):
    total_tuples = 0
    for eC0 in (0, 1, 2):
        budget = 9 + eC0 - D
        if budget < 0: continue
        c_max = 0 if eC0 == 0 else (2 if eC0 == 1 else 3)
        cnt = 0
        for gi, (mask, es) in enumerate(g4):
            if len(es) > budget: continue
            rem_e = budget - len(es)
            n_e = sum(1 for _ in enum_e4(rem_e))
            cnt += n_e * ((c_max + 1) ** 4)
        total_tuples += cnt
    print(f"|U|=4 D={D:2d}: total canonical (G[U], e, c) tuples across |E(C0)|<=2 = {total_tuples}")

# Also test at D=9 whether ONLY P3_weak + P3+u kills ALL |U|=4, |E(C0)|<=2!
D = 9
surv_p3weak_only = 0
for eC0 in (0, 1, 2):
    budget = 9 + eC0 - D
    c_max = 0 if eC0 == 0 else (2 if eC0 == 1 else 3)
    for gi, (mask, es) in enumerate(g4):
        if len(es) > budget: continue
        adj = [set() for _ in range(4)]
        for u, v in es: adj[u].add(v); adj[v].add(u)
        deg = [len(adj[i]) for i in range(4)]
        cp3 = [(c, a, b) for c in range(4) for a, b in itertools.combinations([x for x in range(4) if x != c and x not in adj[c]], 2)]
        for e in enum_e4(budget - len(es)):
            for cvec in itertools.product(range(c_max + 1), repeat=4):
                g = [deg[i] + cvec[i] + e[i] for i in range(4)]
                def lb(u, v): return D - max(g[u], g[v]) - 1
                killed = any(lb(c,a) + lb(c,b) - (D - deg[c] - cvec[c]) >= 1 and min(lb(c,a), lb(c,b)) >= 2 and max(lb(c,a), lb(c,b)) >= 3 for c, a, b in cp3)
                if not killed:
                    surv_p3weak_only += 1
print(f"|U|=4 D=9: survivors under P3_weak ONLY = {surv_p3weak_only}")
