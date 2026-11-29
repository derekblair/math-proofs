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

# 1. Test |U|=4, C0=P3 (p-q-r) at D=7 WITH the 1-line P3-bridge C6:
#    If u1 != u2 have u1 u2 not in E(G) and lb(u1, u2) >= 1 (so S_{u1}^0 n S_{u2}^0 != empty):
#    cannot have (p in N(u1) and r in N(u2)) or (r in N(u1) and p in N(u2)).
#    Also: if u1-u2-u3 is a P3 in G[U], cannot have (p in N(u1) and r in N(u3)) (gives u1-p-q-r-u3-u2-u1 C6!).
#    Also: if u1-u2 in E(G), w in S_{u1}^0 n S_{u2}^0... wait we only know lb for NON-edges u1, u2!
#    Also: what about u1 ~ u2 in E(G), u3 non-adj to u1? No, check ONLY the exact provable C6s!
g4 = all_canonical_graphs(4)
D = 7
eC0 = 2
budget = 9 + eC0 - D  # = 4!
surv_raw = 0
surv_p3bridge = 0
surv_list = []

# Represent N_G(u) n {p, q, r} as bitmask in 0..7: bit0=p, bit1=q, bit2=r
pop = [bin(m).count("1") for m in range(8)]

for gi, (mask, es) in enumerate(g4):
    mU = len(es)
    if mU > budget: continue
    adj = [set() for _ in range(4)]
    for u, v in es: adj[u].add(v); adj[v].add(u)
    deg = [len(adj[i]) for i in range(4)]
    rem_e = budget - mU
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
    # Also P3 in G[U]: (a, w, b) with a-w-b in G[U]
    gp3 = []
    for w in range(4):
        for a, b in itertools.combinations(sorted(adj[w]), 2):
            gp3.append((a, w, b))

    for e in enum_e4(rem_e):
        # First check c-vectors that survive M2 (same as before)
        for cvec in itertools.product(range(4), repeat=4):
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
            if killed: continue
            surv_raw += 1

            # Now test if ANY subset assignment m0,m1,m2,m3 in 0..7 with pop[mi]==cvec[i] avoids:
            # (1) non-edge (u,v) with lb(u,v) >= 1 and ((u~p and v~r) or (u~r and v~p))
            # (2) P3 (a,w,b) in G[U] and ((a~p and b~r) or (a~r and b~p))
            # (3) edge (u,v) in G[U] and NON-edge (u,z) with lb(u,z)>=1? Wait: check:
            #     u - v - r - q - p - ... no that's 6? u-v-p-q-r-z? No, need z~u.
            #     Wait: if u-v in G[U], u~p, v~r, AND there exists w in S_u^0 n S_v^0? Don't know S_u^0 n S_v^0 for edges.
            # (4) If u has deg_H(u) in I_0 >= 2 (i.e. D - g[u] >= 2) and u sees p and r (c_u >= 2 with bit0&bit2):
            #     no immediate C6 with just 1 vertex u (u-p-q-r-u is C4).
            #     WAIT: what if u has N_G(u) n {p,q,r} = {p} and v non-adj u has N_G(v) n {p,q,r} = {p}, and both have N_H in I_0 >= 2?
            #     Let's just check (1) and (2) FIRST!
            masks_for = [[m for m in range(8) if pop[m] == cvec[i]] for i in range(4)]
            # Precompute active non-edge pairs with lb >= 1
            act_ne = [(u, v) for u in range(4) for v in range(u+1, 4) if v not in adj[u] and lb(u, v) >= 1]
            # Wait: also check if u, v non-adj with lb(u,v) >= 1 and BOTH see q? No, u-q-v-w-u is C4.
            # What if u, v non-adj with |N_H(u) n I_0| >= 1, and u sees p, and w in N_H(u) n I_0 sees r (strong adj to qr)?
            # Wait: if u sees ONLY {p} (not q, not r), every w in N_H(u) n I_0 MUST see q or r (strong adj to qr in E(H))!
            # Check if TWO distinct w1, w2 in N_H(u) n I_0: if w1 sees q and w2 sees r -> u-w1-q-r-w2-u is C5 (not C6).
            # What if u~p (not q, not r) and v~p (not q, not r) with u-v non-edge and x in S_u^0 n S_v^0?
            # Let's check ONLY (1) and (2) first!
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
                if ok:
                    any_ok = True; break
            if any_ok:
                surv_p3bridge += 1
                if len(surv_list) < 20:
                    surv_list.append((gi, es, e, cvec))

print(f"|U|=4, C0=P3, D=7: surv_raw={surv_raw} -> after 1-line P3-bridge (1)+(2): surv={surv_p3bridge}")
# Group surv_p3bridge by graph
by_g = {}
for gi, es, e, cvec in surv_list:
    by_g.setdefault((gi, tuple(es)), []).append((e, cvec))
print("Sample surviving (G[U], e, c):")
for item in surv_list[:15]:
    print(" ", item)
