import sys, itertools
sys.dont_write_bytecode = True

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

def enum_e4(max_sum):
    for a in range(max_sum + 1):
        for b in range(max_sum - a + 1):
            for c in range(max_sum - a - b + 1):
                for d in range(max_sum - a - b - c + 1):
                    yield (a, b, c, d)

g4 = all_canonical_graphs(4)
D = 7; eC0 = 2; budget = 9 + eC0 - D  # 4
pop = [bin(m).count("1") for m in range(8)]

surv_by_graph = {}
surv_total = 0
for gi, (mask, es) in enumerate(g4):
    mU = len(es)
    if mU > budget: continue
    adj = [set() for _ in range(4)]
    for u, v in es: adj[u].add(v); adj[v].add(u)
    deg = [len(adj[i]) for i in range(4)]
    rem_e = budget - mU
    cp3 = [(c, a, b) for c in range(4) for a, b in itertools.combinations([x for x in range(4) if x != c and x not in adj[c]], 2)]
    ctris = [(a, b, c) for a, b, c in itertools.combinations(range(4), 3) if b not in adj[a] and c not in adj[a] and c not in adj[b]]
    p3u = [(u,a,w,b) for u in range(4) for a in range(4) if a!=u and a not in adj[u]
           for b in range(a+1,4) if b!=u and b not in adj[u]
           for w in range(4) if w not in (u,a,b) and a in adj[w] and b in adj[w]]
    twok2 = [(x1,y1,x2,y2) for (a1,b1) in es for (a2,b2) in es if len({a1,b1,a2,b2})==4
             for (x1,y1,x2,y2) in [(a1,b1,a2,b2),(a1,b1,b2,a2)] if x2 not in adj[x1] and y2 not in adj[y1]]
    gp3 = [(a,w,b) for w in range(4) for a,b in itertools.combinations(sorted(adj[w]), 2)]

    for e in enum_e4(rem_e):
        for cvec in itertools.product(range(4), repeat=4):
            g = [deg[i] + cvec[i] + e[i] for i in range(4)]
            def lb(u, v): return D - max(g[u], g[v]) - 1
            killed = False
            for c, a, b in cp3:
                lca, lcb = lb(c, a), lb(c, b)
                if lca + lcb - (D - deg[c] - cvec[c]) >= 1 and min(lca, lcb) >= 2 and max(lca, lcb) >= 3:
                    killed = True; break
            if not killed:
                for u, a, w, b in p3u:
                    if min(lb(u,a), lb(u,b)) >= 1 and max(lb(u,a), lb(u,b)) >= 2: killed = True; break
            if not killed:
                for x1, y1, x2, y2 in twok2:
                    if min(lb(x1,x2), lb(y1,y2)) >= 1 and max(lb(x1,x2), lb(y1,y2)) >= 2: killed = True; break
            if not killed:
                for a, b, c in ctris:
                    ls = sorted([lb(a,b), lb(b,c), lb(a,c)])
                    if ls[0] >= 1 and ls[1] >= 2 and ls[2] >= 3: killed = True; break
            if killed: continue

            masks_for = [[m for m in range(8) if pop[m] == cvec[i]] for i in range(4)]
            act_ne = [(u, v) for u in range(4) for v in range(u+1, 4) if v not in adj[u] and lb(u, v) >= 1]
            any_ok = False
            for ms in itertools.product(*masks_for):
                ok = True
                for u, v in act_ne:
                    if ((ms[u] & 1) and (ms[v] & 4)) or ((ms[u] & 4) and (ms[v] & 1)):
                        ok = False; break
                if not ok: continue
                for a, w, b in gp3:
                    if ((ms[a] & 1) and (ms[b] & 4)) or ((ms[a] & 4) and (ms[b] & 1)):
                        ok = False; break
                if not ok: continue
                # New P3-degree-cap lemma: if ms[u] == 0, then |N_H(u) n I_0| = D - g[u] + r_u^{C0} = D - deg[u] - e[u] (since c_u=0 => r_u^{C0}=0!)
                # must be <= (D - 2 - c_q) + 1 = D - 1 - c_q, i.e., deg[u] + e[u] >= 1 + c_q!
                # EVEN BETTER: if ms[u] == 0 and u sees w1, w2 in I_0 both seeing q, AND some v in U sees q and w3 in S_u n S_v...
                c_q = sum(1 for u in range(4) if (ms[u] & 2))
                for u in range(4):
                    if ms[u] == 0:
                        if deg[u] + e[u] < 1 + c_q:
                            ok = False; break
                if not ok: continue
                # Also if ms[u] == 2 (sees ONLY q) and |N_H(u) n I_0| >= 2: no direct cap.
                # What if u sees ONLY {q} and v sees BOTH {p, r} and uv in E(G)? No, u-v-p-q-u is C4.
                # What if TWO vertices u1, u2 both have ms==0, and |S_{u1} n S_{u2}| >= 3:
                #Wait: check what survives just (1)+(2)+(3)!
                any_ok = True; break
            if any_ok:
                surv_total += 1
                surv_by_graph.setdefault((gi, tuple(es)), []).append((e, cvec))

print(f"|U|=4, C0=P3, D=7 after (1)+(2)+(P3-deg-cap): total={surv_total}")
for k, v in sorted(surv_by_graph.items()):
    print(f"  graph {k}: {len(v)} tuples, sample={v[:4]}")
