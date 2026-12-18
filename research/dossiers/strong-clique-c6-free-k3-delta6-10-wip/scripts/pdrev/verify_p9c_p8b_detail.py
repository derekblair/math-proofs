import sys, itertools
sys.dont_write_bytecode = True

# 1. Verify constructive algebraic rule for P9-C (|U|=4, D=9, |E(C0)|<=2):
# Pick c in B = {x in U : dbar_x >= 2} minimizing e_c, breaking ties by MAXIMIZING d_c + c_c;
# pick a, b in N_{\bar{G[U]}}(c) achieving the two SMALLEST values of g(x) = d_x + c_x + e_x.
edges4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
def enum_e(k, max_sum):
    if k == 1:
        for x in range(max_sum + 1): yield (x,)
        return
    for x in range(max_sum + 1):
        for rest in enum_e(k - 1, max_sum - x): yield (x,) + rest

D = 9
fails_strict = 0
max_margin = -999
for eC0 in (0, 1, 2):
    budget = 9 + eC0 - D
    c_max = 0 if eC0 == 0 else (2 if eC0 == 1 else 3)
    for mask in range(1 << 6):
        mU = mask.bit_count()
        if mU > budget: continue
        adj = [set() for _ in range(4)]
        for idx, (u, v) in enumerate(edges4):
            if (mask >> idx) & 1:
                adj[u].add(v); adj[v].add(u)
        deg = [len(adj[i]) for i in range(4)]
        B = [i for i in range(4) if 3 - deg[i] >= 2]
        assert len(B) >= 2
        for e in enum_e(4, budget - mU):
            for cvec in itertools.product(range(c_max + 1), repeat=4):
                g = [deg[i] + cvec[i] + e[i] for i in range(4)]
                def lb(u, v): return D - max(g[u], g[v]) - 1
                min_eB = min(e[i] for i in B)
                cands = [i for i in B if e[i] == min_eB]
                max_dc = max(deg[i] + cvec[i] for i in cands)
                # Check EVERY tie-breaking choice of c and EVERY tie-breaking pair (a,b) minimizing g on N
                for c in cands:
                    if deg[c] + cvec[c] != max_dc: continue
                    N = [x for x in range(4) if x != c and x not in adj[c]]
                    gs = sorted(g[x] for x in N)
                    for a in N:
                        if g[a] != gs[0]: continue
                        for b in N:
                            if b == a or g[b] != gs[1]: continue
                            lca, lcb = lb(c, a), lb(c, b)
                            l3 = lca + lcb - (D - deg[c] - cvec[c])
                            if not (l3 >= 1 and lcb >= 2 and lca >= 3):
                                fails_strict += 1
                            max_margin = max(max_margin, max(g[c], g[a]) + max(g[c], g[b]) - deg[c] - cvec[c])

print(f"P9-C constructive rule (min e_c, max d_c+c_c, two smallest-g nbrs): fails={fails_strict}, max(Ma+Mb-d_c-c_c)={max_margin} (need <= {D-3}=6)")

# 2. Check the exact non-P5 structure of the 2 surviving 7-edge graphs in P8-B
for name, es in [
    ("K2 v 3K1", [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]),
    ("K4 + pend", [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(0,4)]),
]:
    adj = [set() for _ in range(5)]
    for u, v in es: adj[u].add(v); adj[v].add(u)
    has_p5 = set()
    for u in range(5):
        for v in range(u+1, 5):
            rem = [x for x in range(5) if x != u and x != v]
            if any(p[0] in adj[u] and p[1] in adj[p[0]] and p[2] in adj[p[1]] and v in adj[p[2]] for p in itertools.permutations(rem)):
                has_p5.add((u, v))
    valid_S = []
    for k in range(6):
        for sub in itertools.combinations(range(5), k):
            if all((u, v) not in has_p5 for u, v in itertools.combinations(sub, 2)):
                valid_S.append(sub)
    max_sz = max(len(s) for s in valid_S)
    max_sets = [s for s in valid_S if len(s) == max_sz]
    print(f"P8-B {name}: P5_pairs={sorted(has_p5)}, max|S|={max_sz}, max_sets={max_sets}")
