# Neon brainstorm/plan, not a proof; native review pending
"""Section (0): Comprehensive structured + local-search + SAT sanity check for k=4, Delta=9 (target |C| <= 42)."""

import itertools
import random
import time
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

D = 9

def is_c8_free_adj(adj):
    # adj: list of sets, vertices 0..N-1
    N = len(adj)
    for u in range(N):
        nbrs = [w for w in adj[u] if w > u]
        if len(nbrs) < 2:
            continue
        nbr_set = set(nbrs)
        for w1 in nbrs:
            stack = [(w1, (1 << u) | (1 << w1), 1)]
            while stack:
                x, mask, d = stack.pop()
                if d == 6:
                    for y in adj[x]:
                        if y in nbr_set and y > w1 and not ((mask >> y) & 1):
                            return False
                    continue
                for y in adj[x]:
                    if y > u and not ((mask >> y) & 1):
                        stack.append((y, mask | (1 << y), d + 1))
    return True

def is_c8_free(G):
    nodes = list(G.nodes())
    idx = {u: i for i, u in enumerate(nodes)}
    adj = [{idx[v] for v in G.neighbors(u)} for u in nodes]
    return is_c8_free_adj(adj)

def has_path7(adj, u, v):
    # 7-edge simple path from u to v (so adding edge uv makes C8)
    stack = [(u, 1 << u, 0)]
    while stack:
        x, mask, d = stack.pop()
        if d == 6:
            if v in adj[x]:
                return True
            continue
        for y in adj[x]:
            if y != v and not ((mask >> y) & 1):
                stack.append((y, mask | (1 << y), d + 1))
    return False

def is_2k2_free(G):
    E = list(G.edges())
    adj = {u: set(G.neighbors(u)) for u in G.nodes()}
    for i in range(len(E)):
        a, b = E[i]
        for j in range(i + 1, len(E)):
            c, d = E[j]
            if len({a, b, c, d}) == 4:
                if not (c in adj[a] or d in adj[a] or c in adj[b] or d in adj[b]):
                    return False
    return True

print("=== PART 1: Blow-ups of ALL connected 2K2-free graphs on 3..6 vertices ===")
# If H is 2K2-free, any independent-set blow-up (and any blow-up where we make a subset of parts cliques,
# provided the resulting graph stays 2K2-free — actually replacing a vertex by a clique ALWAYS preserves 2K2-freeness!)
# WAIT: verify! If u is replaced by a clique K_s, an edge inside K_s has endpoints with the same external neighbors as u,
# so for any edge e disjoint from K_s: if e had a vertex adjacent to u, it's adjacent to all of K_s; if e had NO vertex adjacent to u,
# then u had an edge in H to somewhere? Wait: an edge inside K_s might miss an edge in H that did NOT touch N[u]!
# So clique-blowup only preserves 2K2-free for vertices that dominate all edges of H (i.e. universal or edge-dominating).
# Independent-set blow-up ALWAYS preserves 2K2-free!
atlas = [g for g in graph_atlas_g() if 3 <= g.number_of_nodes() <= 6 and nx.is_connected(g) and is_2k2_free(g)]
print(f"Found {len(atlas)} connected 2K2-free graphs on 3..6 vertices.")

best_blowup = (0, None, None, None)
for gi, H in enumerate(atlas):
    k = H.number_of_nodes()
    edges_H = list(H.edges())
    nbrs_H = [list(H.neighbors(i)) for i in range(k)]
    # Backtrack part sizes s[0..k-1] >= 1 such that sum_{j in N(i)} s[j] <= D
    # Use upper bound to prune: max edges <= sum_i s[i]*D / 2
    s = [0] * k
    # order vertices by descending degree
    order = sorted(range(k), key=lambda i: -len(nbrs_H[i]))
    def rec(idx):
        global best_blowup
        if idx == k:
            # check degree constraint
            for i in range(k):
                if sum(s[j] for j in nbrs_H[i]) > D:
                    return
            m = sum(s[u] * s[v] for u, v in edges_H)
            if m <= best_blowup[0]:
                return
            # build adj and check C8-free
            off = [0]
            for x in s: off.append(off[-1] + x)
            N = off[-1]
            adj = [set() for _ in range(N)]
            for u, v in edges_H:
                for a in range(off[u], off[u+1]):
                    for b in range(off[v], off[v+1]):
                        adj[a].add(b); adj[b].add(a)
            if is_c8_free_adj(adj):
                best_blowup = (m, k, list(edges_H), list(s))
            return
        v = order[idx]
        # max possible s[v]: for every neighbor u already set (or even not), wait:
        # s[v] <= min over u in N(v) of (D - sum_{w in N(u), w already set} s[w] - #{w in N(u), unset, w!=v})
        ub = D
        for u in nbrs_H[v]:
            used = sum(s[w] for w in nbrs_H[u] if s[w] > 0)
            unset = sum(1 for w in nbrs_H[u] if s[w] == 0 and w != v)
            ub = min(ub, D - used - unset)
        if ub < 1:
            return
        for val in range(ub, 0, -1):
            s[v] = val
            rec(idx + 1)
        s[v] = 0
    rec(0)

print("Best independent-set blow-up of 2K2-free graph (n<=6):", best_blowup)

# Also check blowups WITH clique parts on 3..5 vertices (where C = E(G) must be 2K2-free AND C8-free)
atlas5 = [g for g in graph_atlas_g() if 2 <= g.number_of_nodes() <= 5 and nx.is_connected(g) and is_2k2_free(g)]
best_cblowup = (0, None)
for H in atlas5:
    k = H.number_of_nodes()
    edges_H = list(H.edges())
    nbrs_H = [list(H.neighbors(i)) for i in range(k)]
    # which vertices can be cliques while keeping 2K2-free?
    # A vertex i can have internal edges iff every edge of H-i meets N_H(i)!
    can_clique = []
    for i in range(k):
        ni = set(nbrs_H[i])
        ok = all(u in ni or v in ni or u == i or v == i for u, v in edges_H)
        can_clique.append(ok)
    for clq_mask in range(1 << k):
        if any(((clq_mask >> i) & 1) and not can_clique[i] for i in range(k)):
            continue
        if clq_mask == 0:
            continue
        # backtrack s[0..k-1] >= 1, with s[i]>=2 if bit i set
        s = [0] * k
        def rec2(i):
            global best_cblowup
            if i == k:
                for u in range(k):
                    du = sum(s[w] for w in nbrs_H[u]) + ((s[u] - 1) if ((clq_mask >> u) & 1) else 0)
                    if du > D:
                        return
                m = sum(s[u]*s[v] for u, v in edges_H) + sum(s[u]*(s[u]-1)//2 for u in range(k) if (clq_mask >> u) & 1)
                if m <= best_cblowup[0]:
                    return
                off = [0]
                for x in s: off.append(off[-1] + x)
                N = off[-1]
                adj = [set() for _ in range(N)]
                for u, v in edges_H:
                    for a in range(off[u], off[u+1]):
                        for b in range(off[v], off[v+1]):
                            adj[a].add(b); adj[b].add(a)
                for u in range(k):
                    if (clq_mask >> u) & 1:
                        for a in range(off[u], off[u+1]):
                            for b in range(a + 1, off[u+1]):
                                adj[a].add(b); adj[b].add(a)
                if is_c8_free_adj(adj):
                    best_cblowup = (m, (k, edges_H, clq_mask, list(s)))
                return
            lo = 2 if ((clq_mask >> i) & 1) else 1
            hi = D + 1 if ((clq_mask >> i) & 1) else D
            for val in range(lo, hi + 1):
                s[i] = val
                # quick check on already-set neighbors
                ok = True
                for u in range(i + 1):
                    du = sum(s[w] for w in nbrs_H[u] if w <= i) + ((s[u] - 1) if ((clq_mask >> u) & 1) else 0)
                    rem = sum(1 for w in nbrs_H[u] if w > i)
                    if du + rem > D:
                        ok = False; break
                if ok:
                    rec2(i + 1)
            s[i] = 0
        rec2(0)

print("Best clique-blowup of 2K2-free graph (n<=5):", best_cblowup)

print("\n=== PART 2: Cycles of cliques (C_L with cliques at vertices / shared vertices) ===")
# C_L (L = 3, 4, 5, 6, 7) with cliques K_{a_i} glued along vertices or joined
# Wait: for C_3 of cliques (3 cliques sharing pairwise, or K_a, K_b, K_c joined cyclically -> that's complete tripartite with cliques = K_{a+b+c}!)
# For C_5 of cliques: already covered by best_cblowup when H=C_5 (none of C_5's vertices dominate all edges of C_5!).
# Wait: what if C is a PROPER subset of E(G) in a blowup of C_5 with cliques? E.g., C = only the cross-edges, while cliques inside parts help?
# Adding edges inside parts only ADDS C_8's and consumes degree! Still, let's check cycles of cliques where adjacent cliques share 1 vertex:
# In a ring of L cliques K_{a_i} sharing 1 vertex each (e.g. 3 copies of K_5 in a ring -> 12 vertices), edges in opposite cliques are NOT at distance <= 1!
# Only 2 cliques sharing a cut-vertex s (or s vertices) can have a big strong clique, already checked in sanity0.py (max 35).

print("\n=== PART 3: Multi-start Simulated Annealing / Local Search at Delta=9 ===")
def run_sa(N, seed, iters, init='random'):
    rng = random.Random(seed)
    adj = [set() for _ in range(N)]
    C = set()
    def addG(u, v): adj[u].add(v); adj[v].add(u)
    def delG(u, v): adj[u].discard(v); adj[v].discard(u)
    def strong_pair(e, f):
        a, b = e; c, d = f
        if a == c or a == d or b == c or b == d:
            return True
        return (c in adj[a]) or (d in adj[a]) or (c in adj[b]) or (d in adj[b])

    if init == 'hairy7':
        for a, b in itertools.combinations(range(7), 2):
            addG(a, b); C.add((a, b))
        nxt = 7
        for a in range(7):
            for _ in range(D - 6):
                if nxt < N:
                    addG(a, nxt); C.add((a, nxt)); nxt += 1
    elif init == 'hairy6':
        for a, b in itertools.combinations(range(6), 2):
            addG(a, b); C.add((a, b))
        nxt = 6
        for a in range(6):
            for _ in range(D - 5):
                if nxt < N:
                    addG(a, nxt); C.add((a, nxt)); nxt += 1
    elif init == 'k39':
        for a in range(3):
            for b in range(3, min(12, N)):
                addG(a, b); C.add((a, b))
    elif init == 'k4_3k1':
        # U = {0,1,2,3} K4 + {4,5,6} isolated
        for a, b in itertools.combinations(range(4), 2):
            addG(a, b); C.add((a, b))
    elif init == 'c5blow':
        # (1,1,1,2,8) -> 13 vertices
        parts = [[0], [1], [2], [3,4], list(range(5, min(13, N)))]
        for i in range(5):
            for u in parts[i]:
                for v in parts[(i+1)%5]:
                    addG(u, v); C.add((min(u,v), max(u,v)))
    elif init == 'random':
        # greedily add random C8-free strong edges
        pairs = [(u, v) for u in range(N) for v in range(u + 1, N)]
        rng.shuffle(pairs)
        for u, v in pairs:
            if len(adj[u]) < D and len(adj[v]) < D and not has_path7(adj, u, v):
                addG(u, v)
                if all(strong_pair((u, v), f) for f in C):
                    C.add((u, v))

    E_list = [(u, v) for u in range(N) for v in adj[u] if u < v]
    E_set = set(E_list)
    best = len(C)
    best_state = (list(E_set), sorted(C))

    T0 = 1.2
    for it in range(iters):
        T = T0 * (1.0 - it / iters) + 0.03
        r = rng.random()
        if r < 0.35:
            # add G-edge (try vertices biased toward active vertices or random)
            u = rng.randrange(N); v = rng.randrange(N)
            if u == v: continue
            if u > v: u, v = v, u
            if (u, v) in E_set or len(adj[u]) >= D or len(adj[v]) >= D: continue
            if has_path7(adj, u, v): continue
            addG(u, v); E_set.add((u, v))
            if all(strong_pair((u, v), f) for f in C):
                C.add((u, v))
        elif r < 0.55:
            if not E_set: continue
            e = rng.choice(tuple(E_set))
            inC = e in C
            if inC and rng.random() > pow(2.71828, -1.0 / T): continue
            delG(*e); E_set.discard(e); C.discard(e)
            # check strongness of remaining C
            Clist = list(C)
            ok = True
            # only pairs that could have relied on edge e=(u,v): edges touching u or v
            eu, ev = e
            # actually fast enough to check pairs where one touches eu and the other touches ev
            Au = [f for f in Clist if eu in f]
            Av = [f for f in Clist if ev in f]
            for f1 in Au:
                for f2 in Av:
                    if not strong_pair(f1, f2):
                        ok = False; break
                if not ok: break
            if not ok:
                addG(*e); E_set.add(e)
                if inC: C.add(e)
        elif r < 0.80:
            # swap: drop 1 C-edge and try to add 2 G/C-edges
            nonC = [e for e in E_set if e not in C]
            if nonC:
                rng.shuffle(nonC)
                for e in nonC[:15]:
                    if all(strong_pair(e, f) for f in C):
                        C.add(e); break
        elif r < 0.92:
            # swap a C-edge out and try to pull in >=1 incompatible edges
            if C:
                e = rng.choice(tuple(C))
                C.discard(e)
                added = []
                nonC = [f for f in E_set if f not in C and f != e]
                rng.shuffle(nonC)
                for f in nonC[:25]:
                    if all(strong_pair(f, g) for g in C):
                        C.add(f); added.append(f)
                if len(added) == 0 and rng.random() > pow(2.71828, -1.0 / T):
                    C.add(e)
        else:
            if C and rng.random() < pow(2.71828, -1.0 / T) * 0.4:
                C.discard(rng.choice(tuple(C)))

        if len(C) > best:
            best = len(C)
            best_state = (list(E_set), sorted(C))
            if best >= 43:
                print(f"!!! COUNTEREXAMPLE FOUND: |C|={best} N={N} init={init} seed={seed} it={it} !!!")
                return best, best_state
    return best, best_state

configs = [
    (16, 101, 40000, 'random'),
    (20, 102, 40000, 'random'),
    (24, 103, 40000, 'random'),
    (28, 104, 40000, 'random'),
    (32, 105, 40000, 'random'),
    (36, 106, 40000, 'random'),
    (28, 201, 50000, 'hairy7'),
    (32, 202, 50000, 'hairy7'),
    (35, 203, 50000, 'hairy7'),
    (30, 301, 40000, 'hairy6'),
    (28, 401, 40000, 'k39'),
    (30, 501, 40000, 'k4_3k1'),
    (24, 601, 40000, 'c5blow'),
]

t0 = time.time()
overall_best = 0
for N, seed, iters, init in configs:
    b, st = run_sa(N, seed, iters, init)
    overall_best = max(overall_best, b)
    print(f"SA N={N:2d} init={init:8s} seed={seed} iters={iters} -> best |C|={b:2d} (|E|={len(st[0])})", flush=True)
    if b >= 43:
        break
print(f"SA done in {time.time()-t0:.1f}s, overall best = {overall_best}")
