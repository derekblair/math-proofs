# Neon critique of a plan, not a proof; native review pending
"""Section (1) independent target sanity tests at k=4, Delta=9 (searching for |C| >= 43)
on families missed by PROOF_K4D9.md §0:
  1. Mixed clique+independent blow-ups of ALL 6-vertex connected 2K2-free graphs (plan stopped at n<=5).
  2. Generalized split / K_a v H / C_5-with-chords graphs where C is a PROPER subset of E(G) (non-2K2-free).
  3. Targeted CEGAR-SAT (C subsetneq E(G) allowed!) on:
     (a) Hardest surviving (7,0) barrier orbits from exp_final_check.py with |W| in {10, 12, 14};
     (b) Cell (4,3) (G[U]=K4-F + dense 7v/8v Q + W with non-C bridges);
     (c) Cell (3,4) (9v 3-hub and non-3-hub Q + U + W with non-C bridges);
     (d) Cell (2,5) (11v e=25 survivor Q + U + W with non-C bridges).
"""

import itertools
import time
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

D = 9

def is_c8_free_adj(adj):
    N = len(adj)
    for u in range(N):
        nbrs = [w for w in adj[u] if w > u]
        if len(nbrs) < 2: continue
        nset = set(nbrs)
        for w1 in nbrs:
            stack = [(w1, (1 << u) | (1 << w1), 1)]
            while stack:
                x, mask, d = stack.pop()
                if d == 6:
                    for y in adj[x]:
                        if y in nset and y > w1 and not ((mask >> y) & 1):
                            return False
                    continue
                for y in adj[x]:
                    if y > u and not ((mask >> y) & 1):
                        stack.append((y, mask | (1 << y), d + 1))
    return True

def find_c8s_limit(adj, limit=40):
    N = len(adj)
    found = []
    for u in range(N):
        nbrs = [w for w in adj[u] if w > u]
        if len(nbrs) < 2: continue
        nset = set(nbrs)
        for w1 in nbrs:
            stack = [(w1, (1 << u) | (1 << w1), [u, w1])]
            while stack:
                x, mask, path = stack.pop()
                if len(path) == 7:
                    for y in adj[x]:
                        if y in nset and y > w1 and not ((mask >> y) & 1):
                            found.append(path + [y])
                            if len(found) >= limit: return found
                    continue
                for y in adj[x]:
                    if y > u and not ((mask >> y) & 1):
                        stack.append((y, mask | (1 << y), path + [y]))
    return found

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

# === TEST 1: Mixed clique+independent blow-ups of ALL connected 2K2-free graphs on n = 6 ===
print("=== TEST 1: Mixed clique+indep blow-ups of connected 2K2-free graphs on n=6 (missed by plan's n<=5) ===", flush=True)
t0 = time.time()
atlas6 = [g for g in graph_atlas_g() if g.number_of_nodes() == 6 and nx.is_connected(g) and is_2k2_free(g)]
best6c = (0, None)
checked_cfgs = 0
for H in atlas6:
    k = 6
    edges_H = list(H.edges())
    nbrs_H = [list(H.neighbors(i)) for i in range(k)]
    # A part i can be a clique (with all internal edges in C) iff every edge of H-i meets N_H(i).
    # ALSO: we allow internal clique edges to be NON-C (Wait: non-C clique edges only hurt C8-free & degree unless they join other edges, which in a 2K2-free base isn't needed).
    can_clq = [all(u in nbrs_H[i] or v in nbrs_H[i] or u == i or v == i for u, v in edges_H) for i in range(k)]
    # Also check: can two clique parts both be >=2 if they are non-adjacent? Yes if each dominates all edges of H!
    valid_masks = [m for m in range(1, 1 << k) if all(not ((m >> i) & 1) or can_clq[i] for i in range(k))]
    for cm in valid_masks:
        checked_cfgs += 1
        s = [0] * k
        # order by degree desc
        order = sorted(range(k), key=lambda i: -(len(nbrs_H[i]) + ((cm >> i) & 1)))
        def rec(idx):
            global best6c
            if idx == k:
                for u in range(k):
                    du = sum(s[w] for w in nbrs_H[u]) + ((s[u] - 1) if ((cm >> u) & 1) else 0)
                    if du > D: return
                m = sum(s[u] * s[v] for u, v in edges_H) + sum(s[u] * (s[u] - 1) // 2 for u in range(k) if (cm >> u) & 1)
                if m <= best6c[0]: return
                off = [0]
                for x in s: off.append(off[-1] + x)
                N = off[-1]
                adj = [set() for _ in range(N)]
                for u, v in edges_H:
                    for a in range(off[u], off[u+1]):
                        for b in range(off[v], off[v+1]):
                            adj[a].add(b); adj[b].add(a)
                for u in range(k):
                    if (cm >> u) & 1:
                        for a in range(off[u], off[u+1]):
                            for b in range(a + 1, off[u+1]):
                                adj[a].add(b); adj[b].add(a)
                if is_c8_free_adj(adj):
                    best6c = (m, (edges_H, cm, list(s)))
                return
            v = order[idx]
            is_c = (cm >> v) & 1
            lo = 2 if is_c else 1
            ub = D + 1 if is_c else D
            # upper bound from v's own degree and neighbors' degrees
            used_v = sum(s[w] for w in nbrs_H[v] if s[w] > 0)
            unset_v = sum((2 if ((cm >> w) & 1) else 1) for w in nbrs_H[v] if s[w] == 0)
            if is_c:
                ub = min(ub, D + 1 - used_v - unset_v)
            for u in nbrs_H[v]:
                used = sum(s[w] for w in nbrs_H[u] if s[w] > 0) + ((s[u] - 1) if (s[u] > 0 and ((cm >> u) & 1)) else 0)
                unset = sum((2 if ((cm >> w) & 1) else 1) for w in nbrs_H[u] if s[w] == 0 and w != v) + (1 if (s[u] == 0 and ((cm >> u) & 1)) else 0)
                ub = min(ub, D - used - unset)
            if ub < lo: return
            for val in range(ub, lo - 1, -1):
                s[v] = val
                rec(idx + 1)
            s[v] = 0
        rec(0)
print(f"  n=6 2K2-free graphs: {len(atlas6)}, clique-mask configs: {checked_cfgs}, best |C| = {best6c[0]} ({time.time()-t0:.2f}s)")
if best6c[1]:
    print(f"  witness: edges={best6c[1][0]}, clq_mask={bin(best6c[1][1])}, sizes={best6c[1][2]}", flush=True)

# === TEST 2: Generalized K_a join H + pendants (with C subsetneq E(G) allowed!) ===
print("\n=== TEST 2: Generalized K_a v H + pendants (a in 2..6, small graphs H on <=6v, C subsetneq E) ===", flush=True)
t0 = time.time()
best_join = (0, None)
# For a in 2..6, take any graph H on b in 2..7 vertices, form G0 = K_a v H, add max pendants at K_a (deg <= 9).
# Every edge meeting K_a is in C! Edges inside H: at most one maximal clique in L(H)^2 can ALSO enter C,
# OR we keep H edges as non-C support edges? Wait: adding non-C edges inside H only creates C8s without helping edges meeting K_a (which already all touch K_a, hence are already pairwise strong!).
# Wait: what if we take (K_a - F) v H + pendants at U, where H provides common neighbors for F-pairs AND edges inside H enter C?!
# Let's test ALL graphs G = (K_a) v H + pendants first (including H having edges in C when 2K2-free).
for a in range(2, 7):
    for b in range(2, min(8, D - a + 2)):
        for H in graph_atlas_g():
            if H.number_of_nodes() != b: continue
            if max((d for _, d in H.degree()), default=0) + a > D: continue
            # Build K_a v H + pendants at K_a
            G = nx.Graph()
            for u, v in itertools.combinations(range(a), 2): G.add_edge(u, v)
            for u in range(a):
                for v in range(a, a + b): G.add_edge(u, v)
            for u, v in H.edges(): G.add_edge(a + u, a + v)
            # Check C8-free BEFORE pendants (pendants don't create C8!)
            adj = [set(G.neighbors(i)) for i in range(a + b)]
            if not is_c8_free_adj(adj): continue
            # Edges meeting K_a: a*D - a*(a-1)//2 (using pendants on remaining K_a degree!)
            base_c = a * D - a * (a - 1) // 2
            # Plus max subset of E(H) that forms a strong clique WITH edges meeting K_a:
            # An edge xy in H is strong with ALL edges touching K_a (since x,y are adj to ALL of K_a!!).
            # Two edges in H are strong with each other iff they are not an induced 2K2 in H!
            # So we can add max clique of L(H)^2!
            EH = list(H.edges())
            if not EH:
                c_tot = base_c
            else:
                adjH = {u: set(H.neighbors(u)) for u in H.nodes()}
                LG2 = nx.Graph(); LG2.add_nodes_from(range(len(EH)))
                for i in range(len(EH)):
                    u1, v1 = EH[i]
                    for j in range(i + 1, len(EH)):
                        u2, v2 = EH[j]
                        if len({u1,v1,u2,v2}) < 4 or u2 in adjH[u1] or v2 in adjH[u1] or u2 in adjH[v1] or v2 in adjH[v1]:
                            LG2.add_edge(i, j)
                max_h = max(len(cl) for cl in nx.find_cliques(LG2))
                c_tot = base_c + max_h
            if c_tot > best_join[0]:
                best_join = (c_tot, (a, b, list(H.edges()), base_c))
print(f"  Best (K_a v H + pendants) with max strong clique in H: |C| = {best_join[0]}, witness={best_join[1]} ({time.time()-t0:.2f}s)", flush=True)

    # Skip TEST 1 re-run? No, keep fast (~12s) OR add TEST 2b right after TEST 2
print("\n=== TEST 2b: Hairy-K7 / G4(2) / split-with-pendants & non-2K2-free bridge perturbations ===", flush=True)
# Check all C8-free graphs on n=7 (from atlas) as core K + max pendants on any clique subset S of K (every edge in S-pendants is strong with C_core if S dominates C_core!)
# More generally: core H on n in 5..7 vertices, pick C_core subset of E(H) that is a strong clique in H (allowing non-C edges in E(H)\C_core!).
# Attach p_v pendants (all in C) to each v in H! Two pendant edges u-x, v-y are strong iff uv in E(H)!
# A pendant edge u-x is strong with e=ab in C_core iff u in {a,b} or u is adj to a or b in H!
# So the set S of vertices allowed to receive >=1 pendant MUST be a clique in H AND must dominate every edge of C_core!
best_hairy = (0, None)
for ncore in (5, 6, 7):
    for H in graph_atlas_g():
        if H.number_of_nodes() != ncore: continue
        if max((d for _, d in H.degree()), default=0) > D: continue
        adjH = [set(H.neighbors(i)) for i in range(ncore)]
        if not is_c8_free_adj(adjH): continue
        EH = list(H.edges())
        # For each clique S in H (since pendants on S force S to be a clique in H!)
        for S in nx.enumerate_all_cliques(H):
            Sset = set(S)
            # Edges of H eligible to be in C_core with S-pendants: must touch S or have endpoint adjacent to ALL of S
            elig = [e for e in EH if all(u in e or (e[0] in adjH[u]) or (e[1] in adjH[u]) for u in S)]
            # Max strong clique inside elig (using ALL edges of H as bridge edges!)
            if not elig:
                max_c = 0
            else:
                LG2 = nx.Graph(); LG2.add_nodes_from(range(len(elig)))
                for i in range(len(elig)):
                    u1, v1 = elig[i]
                    for j in range(i + 1, len(elig)):
                        u2, v2 = elig[j]
                        if len({u1,v1,u2,v2}) < 4 or u2 in adjH[u1] or v2 in adjH[u1] or u2 in adjH[v1] or v2 in adjH[v1]:
                            LG2.add_edge(i, j)
                max_c = max(len(cl) for cl in nx.find_cliques(LG2))
            pend = sum(D - len(adjH[u]) for u in S)
            tot = max_c + pend
            if tot > best_hairy[0]:
                best_hairy = (tot, (ncore, len(EH), len(S), max_c, pend, sorted(d for _, d in H.degree())))
print(f"  Exhaustive 5..7v core (C subsetneq E(H) allowed!) + max pendants: best |C| = {best_hairy[0]}, detail={best_hairy[1]}", flush=True)

# === TEST 3: Targeted CEGAR-SAT (C subsetneq E(G) allowed!) on hard (7,0) orbits with larger W, plus (4,3), (3,4), (2,5) ===
def cegar_cell(name, u_sz, GU_edges, q_sz, CQ_edges, Wsz, target=43, max_iters=120, max_sec=18.0, extra_Q_edges=True):
    """Exact CEGAR-SAT for a cell with U (0..u-1), fixed G[U], fixed C[Q] (u..u+q-1), and W (u+q..u+q+W-1).
    Allows C subsetneq E(G), extra G-edges inside Q (if extra_Q_edges), G-edges U-Q, U-W, Q-W, W-W,
    and C-edges inside U, U-Q, U-W (plus fixed C[Q]). Checks if |C| >= target is SAT & C8-free."""
    t0 = time.time()
    GU = {tuple(sorted(e)) for e in GU_edges}
    CQ = {tuple(sorted((u_sz + a, u_sz + b))) for a, b in CQ_edges}
    N = u_sz + q_sz + Wsz
    vid = 1
    xvar = {} # G-edge vars for non-fixed pairs
    cvar = {} # C-edge vars for possible C-edges (inside U, U-Q, U-W; CQ are fixed in C)
    fixed_G = set(GU) | set(CQ)
    fixed_nonG = {(a, b) for a in range(u_sz) for b in range(a + 1, u_sz) if (a, b) not in GU}
    for a in range(N):
        for b in range(a + 1, N):
            if (a, b) in fixed_G or (a, b) in fixed_nonG:
                continue
            if not extra_Q_edges and u_sz <= a < u_sz + q_sz and u_sz <= b < u_sz + q_sz:
                fixed_nonG.add((a, b))
                continue
            xvar[(a, b)] = vid; vid += 1
    for e in sorted(GU):
        cvar[e] = vid; vid += 1
    for a in range(u_sz):
        for b in range(u_sz, N):
            cvar[(a, b)] = vid; vid += 1
    top = vid - 1

    def g_lit(a, b):
        if a > b: a, b = b, a
        if (a, b) in fixed_G: return True
        if (a, b) in fixed_nonG: return False
        return xvar[(a, b)]

    clauses = []
    # c -> g
    for e, cv in cvar.items():
        gl = g_lit(*e)
        if gl is False: clauses.append([-cv])
        elif gl is not True: clauses.append([-cv, gl])

    # degree <= D
    for v in range(N):
        fdeg = sum(1 for w in range(N) if w != v and g_lit(v, w) is True)
        if fdeg > D:
            print(f"  CEGAR {name:24s}: UNSAT (fixed deg>{D})")
            return "UNSAT"
        lits = [g_lit(v, w) for w in range(N) if w != v and type(g_lit(v, w)) is int]
        cap = D - fdeg
        if cap < len(lits):
            cnf = CardEnc.atmost(lits=lits, bound=cap, top_id=top, encoding=EncType.seqcounter)
            clauses.extend(cnf.clauses); top = cnf.nv

    # |C| >= target => sum(cvar) >= target - len(CQ)
    need_c = target - len(CQ)
    all_c = list(cvar.values())
    if need_c > len(all_c):
        print(f"  CEGAR {name:24s}: UNSAT (max C < target)")
        return "UNSAT"
    if need_c > 0:
        cnf = CardEnc.atleast(lits=all_c, bound=need_c, top_id=top, encoding=EncType.seqcounter)
        clauses.extend(cnf.clauses); top = cnf.nv

    # Strong clique: (1) CQ vs cvar, (2) cvar vs cvar
    c_items = list(cvar.items())
    for (p, q) in sorted(CQ):
        for (a, b), cv in c_items:
            if len({p, q, a, b}) < 4: continue
            joins = [g_lit(x, y) for x in (p, q) for y in (a, b)]
            if any(j is True for j in joins): continue
            lits = [j for j in joins if type(j) is int]
            clauses.append([-cv] + lits)
    for i in range(len(c_items)):
        (a, b), cv1 = c_items[i]
        for j in range(i + 1, len(c_items)):
            (c, d), cv2 = c_items[j]
            if len({a, b, c, d}) < 4: continue
            joins = [g_lit(x, y) for x in (a, b) for y in (c, d)]
            if any(x is True for x in joins): continue
            lits = [x for x in joins if type(x) is int]
            clauses.append([-cv1, -cv2] + lits)

    # W symmetry breaking: lex order on x[0..u-1, w]
    if Wsz >= 2:
        for w in range(Wsz - 1):
            w1, w2 = u_sz + q_sz + w, u_sz + q_sz + w + 1
            eq_prev = None
            for u in range(u_sz):
                a = xvar[(u, w1)]; b = xvar[(u, w2)]
                if eq_prev is None:
                    clauses.append([a, -b])
                    eq_cur = top + 1; top += 1
                    clauses.extend([[-eq_cur, -a, b], [-eq_cur, a, -b], [eq_cur, a, b], [eq_cur, -a, -b]])
                else:
                    clauses.append([-eq_prev, a, -b])
                    if u < u_sz - 1:
                        eq_cur = top + 1; top += 1
                        clauses.extend([[-eq_cur, eq_prev], [-eq_cur, -a, b], [-eq_cur, a, -b],
                                        [eq_cur, -eq_prev, a, b], [eq_cur, -eq_prev, -a, -b]])
                eq_prev = eq_cur

    with Solver(name='cadical195', bootstrap_with=clauses) as solver:
        cuts = 0
        for it in range(max_iters):
            if time.time() - t0 > max_sec:
                print(f"  CEGAR {name:24s} (N={N:2d}, target={target}): TIMEOUT({it} iters, {cuts} cuts, {time.time()-t0:.2f}s)", flush=True)
                return "TIMEOUT"
            solver.conf_budget(200000)
            res = solver.solve_limited(expect_interrupt=True)
            if res is None:
                print(f"  CEGAR {name:24s} (N={N:2d}, target={target}): CONFLIMIT({it} iters, {cuts} cuts, {time.time()-t0:.2f}s)", flush=True)
                return "CONFLIMIT"
            if not res:
                print(f"  CEGAR {name:24s} (N={N:2d}, target={target}): UNSAT in {it:3d} iters / {cuts:4d} cuts ({time.time()-t0:.2f}s)", flush=True)
                return "UNSAT"
            pos = {l for l in solver.get_model() if l > 0}
            adj = [set() for _ in range(N)]
            for a, b in fixed_G: adj[a].add(b); adj[b].add(a)
            for (a, b), v in xvar.items():
                if v in pos: adj[a].add(b); adj[b].add(a)
            cycs = find_c8s_limit(adj, limit=50)
            if not cycs:
                csize = len(CQ) + sum(1 for v in cvar.values() if v in pos)
                esize = len(fixed_G) + sum(1 for v in xvar.values() if v in pos)
                print(f"  !!! COUNTEREXAMPLE {name}: SAT C8-FREE |C|={csize}, |E|={esize}, N={N} !!!", flush=True)
                return "SAT"
            for cyc in cycs:
                cl = []
                for idx in range(8):
                    a, b = cyc[idx], cyc[(idx + 1) % 8]
                    if a > b: a, b = b, a
                    if (a, b) in xvar: cl.append(-xvar[(a, b)])
                solver.add_clause(cl)
                cuts += 1
        print(f"  CEGAR {name:24s} (N={N:2d}, target={target}): BUDGET({max_iters} iters, {cuts} cuts) ({time.time()-t0:.2f}s)", flush=True)
        return "BUDGET"

print("\n=== TEST 3: Targeted CEGAR-SAT (C subsetneq E(G) allowed!) on hard (7,0), (4,3), (3,4), (2,5) barriers ===", flush=True)
# (7,0) hardest surviving F-classes from exp_final_check.py (larger W = 10, 12)
atlas7 = {gi: g for gi, g in enumerate(graph_atlas_g()) if g.number_of_nodes() == 7}
for fid, lbl in [(314, "70_(K6-e)+K1"), (790, "70_K5+2K1"), (1184, "70_K4+3K1"), (1208, "70_F1208_e6")]:
    Fg = atlas7[fid]
    GU = [(a, b) for a, b in itertools.combinations(range(7), 2) if not Fg.has_edge(a, b)]
    cegar_cell(f"{lbl}_W10", 7, GU, 0, [], Wsz=10, target=43, max_iters=80)
    cegar_cell(f"{lbl}_W12", 7, GU, 0, [], Wsz=12, target=43, max_iters=60)

# (4,3): C7 e=16 (unique QH-open 7v graph, K6+pendant!) and K5+K3 (e=13) with F=K1,3 and F=K3+K1
c7_16 = [g for g in graph_atlas_g() if g.number_of_nodes() == 7 and sorted(d for _, d in g.degree()) == [1,5,5,5,5,5,6]][0]
cegar_cell("43_K6pend_GU=K3+K1_W8", 4, [(0,1),(0,2),(1,2)], 7, list(c7_16.edges()), Wsz=8, target=43, max_iters=80)
cegar_cell("43_K6pend_GU=K1,3_W8",  4, [(0,1),(0,2),(0,3)], 7, list(c7_16.edges()), Wsz=8, target=43, max_iters=80)
cegar_cell("43_K5+K3_GU=I4_W8",      4, [], 8, list(itertools.combinations(range(5),2))+[(5,6),(6,7),(5,7)], Wsz=8, target=43, max_iters=80)

# (5,2): Q=K5 with non-C bridges (e.g. GU=K4+K1, GU=K3+2K1)
cegar_cell("52_K5_GU=K4+K1_W8",      5, list(itertools.combinations(range(4),2)), 5, list(itertools.combinations(range(5),2)), Wsz=8, target=43, max_iters=80)
cegar_cell("52_K5_GU=K3+2K1_W8",     5, [(0,1),(0,2),(1,2)], 5, list(itertools.combinations(range(5),2)), Wsz=8, target=43, max_iters=80)

# (3,4): 9v survivor e=21 (hub) and 9v non-3-hub survivor e=19 with GU=I3, K3
def load_g6(p):
    return [nx.from_graph6_bytes(l.strip().encode()) for l in open(p) if l.strip() and not l.startswith("#")]

g9_21 = load_g6("/tmp/k4d9/d7_n9_e21.g6")
for idx, g in enumerate(g9_21):
    degs = sorted((d for _, d in g.degree()), reverse=True)
    if degs[:3] == [8, 8, 7]:
        cegar_cell("34_9v_e21_hub_GU=I3_W7", 3, [], 9, list(g.edges()), Wsz=7, target=43, max_iters=80)
        cegar_cell("34_9v_e21_hub_GU=K3_W7", 3, [(0,1),(0,2),(1,2)], 9, list(g.edges()), Wsz=7, target=43, max_iters=80)
        break

g9_19 = load_g6("/tmp/k4d9/d7_n9_e19.g6")
for g in g9_19:
    # find a non-3-hub (tau >= 4) graph that is 7-set dense-free (max 7-sub <= 17)
    is_3hub = any(all(u in T or v in T for u, v in g.edges()) for T in itertools.combinations(range(9), 3))
    if not is_3hub:
        cegar_cell("34_9v_e19_n3h_GU=I3_W7", 3, [], 9, list(g.edges()), Wsz=7, target=43, max_iters=80)
        cegar_cell("34_9v_e19_n3h_GU=K3_W7", 3, [(0,1),(0,2),(1,2)], 9, list(g.edges()), Wsz=7, target=43, max_iters=80)
        break

# (2,5): the 3 surviving 11v e=25 graphs with GU=I2
g11_25 = load_g6("/tmp/k4d9/d7_n11_e25.g6")
tested_11 = 0
for g in g11_25:
    degs = sorted((d for _, d in g.degree()), reverse=True)
    if degs in ([9,9,8,3,3,3,3,3,3,3,3], [9,9,9,3,3,3,3,3,3,3,2], [9,9,9,4,3,3,3,3,3,3,1]):
        tested_11 += 1
        cegar_cell(f"25_11v_e25_s{tested_11}_W8", 2, [], 11, list(g.edges()), Wsz=8, target=43, max_iters=80)
        cegar_cell(f"25_11v_e25_s{tested_11}_K2_W8", 2, [(0,1)], 11, list(g.edges()), Wsz=8, target=43, max_iters=80)
