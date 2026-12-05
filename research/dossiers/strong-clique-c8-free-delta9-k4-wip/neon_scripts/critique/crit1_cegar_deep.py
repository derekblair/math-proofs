# Neon critique of a plan, not a proof; native review pending
"""Deeper Section (1) CEGAR-SAT & structured non-2K2-free tests (target |C| >= 43 at k=4, Delta=9):
  1. Deeper CEGAR-SAT (C subsetneq E(G) allowed, max_iters=3000, max_sec=12s) on:
     - (7,0) hardest F-classes at W=10, 12 (incl. K4+3K1 with forced g=2 non-C edges inside K4!)
     - (4,3) K6+pendant & K5+K3 at W=8
     - (5,2) K5 with GU=K4+K1, K3+2K1, 2K2+K1 at W=8
  2. Structured non-2K2-free construction search:
     - Core H on 8v (from d7_n8_e16..19.g6) + max pendants on any clique S <= H (C subsetneq E(H) allowed!)
     - Turan / generalized G4(t) perturbations: K_a v I_b with non-C edges inside I_b + pendants + shared W-leaves of deg 2..3.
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

def find_c8s_limit(adj, limit=120):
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

def cegar_cell(name, u_sz, GU_edges, q_sz, CQ_edges, Wsz, target=43, max_iters=3000, max_sec=12.0, min_nonC_U=0):
    t0 = time.time()
    GU = {tuple(sorted(e)) for e in GU_edges}
    CQ = {tuple(sorted((u_sz + a, u_sz + b))) for a, b in CQ_edges}
    N = u_sz + q_sz + Wsz
    vid = 1
    xvar = {}
    cvar = {}
    fixed_G = set(GU) | set(CQ)
    fixed_nonG = {(a, b) for a in range(u_sz) for b in range(a + 1, u_sz) if (a, b) not in GU}
    for a in range(N):
        for b in range(a + 1, N):
            if (a, b) in fixed_G or (a, b) in fixed_nonG:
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
    for e, cv in cvar.items():
        gl = g_lit(*e)
        if gl is False: clauses.append([-cv])
        elif gl is not True: clauses.append([-cv, gl])

    if min_nonC_U > 0:
        u_c = [cvar[e] for e in sorted(GU)]
        if len(u_c) - min_nonC_U >= 0:
            cnf = CardEnc.atmost(lits=u_c, bound=len(u_c) - min_nonC_U, top_id=top, encoding=EncType.seqcounter)
            clauses.extend(cnf.clauses); top = cnf.nv

    for v in range(N):
        fdeg = sum(1 for w in range(N) if w != v and g_lit(v, w) is True)
        if fdeg > D:
            print(f"  CEGAR {name:28s}: UNSAT (fixed deg>{D})")
            return "UNSAT"
        lits = [g_lit(v, w) for w in range(N) if w != v and type(g_lit(v, w)) is int]
        cap = D - fdeg
        if cap < len(lits):
            cnf = CardEnc.atmost(lits=lits, bound=cap, top_id=top, encoding=EncType.seqcounter)
            clauses.extend(cnf.clauses); top = cnf.nv

    need_c = target - len(CQ)
    all_c = list(cvar.values())
    if need_c > len(all_c):
        print(f"  CEGAR {name:28s}: UNSAT (max C < target)")
        return "UNSAT"
    if need_c > 0:
        cnf = CardEnc.atleast(lits=all_c, bound=need_c, top_id=top, encoding=EncType.seqcounter)
        clauses.extend(cnf.clauses); top = cnf.nv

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

    # Also forbid W-W edges inside W? NO! Keep W-W edges allowed (non-C bridges!), just lex-order W on U-neighborhood.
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
                print(f"  CEGAR {name:28s} (N={N:2d}): TIMEOUT({it} iters, {cuts} cuts, {time.time()-t0:.2f}s)", flush=True)
                return "TIMEOUT"
            solver.conf_budget(300000)
            res = solver.solve_limited(expect_interrupt=True)
            if res is None:
                print(f"  CEGAR {name:28s} (N={N:2d}): CONFLIMIT({it} iters, {cuts} cuts, {time.time()-t0:.2f}s)", flush=True)
                return "CONFLIMIT"
            if not res:
                print(f"  CEGAR {name:28s} (N={N:2d}): UNSAT in {it:4d} iters / {cuts:6d} cuts ({time.time()-t0:.2f}s)", flush=True)
                return "UNSAT"
            pos = {l for l in solver.get_model() if l > 0}
            adj = [set() for _ in range(N)]
            for a, b in fixed_G: adj[a].add(b); adj[b].add(a)
            for (a, b), v in xvar.items():
                if v in pos: adj[a].add(b); adj[b].add(a)
            cycs = find_c8s_limit(adj, limit=120)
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
        print(f"  CEGAR {name:28s} (N={N:2d}): BUDGET({max_iters} iters, {cuts} cuts, {time.time()-t0:.2f}s)", flush=True)
        return "BUDGET"

print("=== DEEP CEGAR-SAT (C subsetneq E(G) allowed, W-W bridges allowed, target=43) ===", flush=True)
atlas7 = {gi: g for gi, g in enumerate(graph_atlas_g()) if g.number_of_nodes() == 7}
for fid, lbl in [(314, "70_(K6-e)+K1"), (790, "70_K5+2K1"), (1184, "70_K4+3K1")]:
    Fg = atlas7[fid]
    GU = [(a, b) for a, b in itertools.combinations(range(7), 2) if not Fg.has_edge(a, b)]
    cegar_cell(f"{lbl}_W10", 7, GU, 0, [], Wsz=10, target=43, max_sec=10.0)
    if fid == 1184:
        cegar_cell(f"{lbl}_g>=2_W12", 7, GU, 0, [], Wsz=12, target=43, max_sec=10.0, min_nonC_U=2)

c7_16 = [g for g in graph_atlas_g() if g.number_of_nodes() == 7 and sorted(d for _, d in g.degree()) == [1,5,5,5,5,5,6]][0]
cegar_cell("43_K6pend_GU=K3+K1_W8", 4, [(0,1),(0,2),(1,2)], 7, list(c7_16.edges()), Wsz=8, target=43, max_sec=10.0)
cegar_cell("43_K6pend_GU=K1,3_W8",  4, [(0,1),(0,2),(0,3)], 7, list(c7_16.edges()), Wsz=8, target=43, max_sec=10.0)
cegar_cell("43_K5+K3_GU=I4_W8",      4, [], 8, list(itertools.combinations(range(5),2))+[(5,6),(6,7),(5,7)], Wsz=8, target=43, max_sec=10.0)
cegar_cell("52_K5_GU=K4+K1_W8",      5, list(itertools.combinations(range(4),2)), 5, list(itertools.combinations(range(5),2)), Wsz=8, target=43, max_sec=10.0)
cegar_cell("52_K5_GU=2K2+K1_W8",     5, [(0,1),(2,3)], 5, list(itertools.combinations(range(5),2)), Wsz=8, target=43, max_sec=10.0)

print("\n=== 8v dense-free cores (e=16..19) + max pendants on any clique S (C subsetneq E(H) allowed) ===", flush=True)
t0 = time.time()
best8 = (0, None)
for e in (19, 18, 17, 16):
    p = f"/tmp/k4d9/d7_n8_e{e}.g6"
    for line in open(p):
        line = line.strip()
        if not line or line.startswith("#"): continue
        H = nx.from_graph6_bytes(line.encode())
        adjH = [set(H.neighbors(i)) for i in range(8)]
        EH = list(H.edges())
        for S in nx.enumerate_all_cliques(H):
            elig = [ed for ed in EH if all(u in ed or (ed[0] in adjH[u]) or (ed[1] in adjH[u]) for u in S)]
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
            if max_c + pend > best8[0]:
                best8 = (max_c + pend, (e, len(S), max_c, pend, sorted(d for _, d in H.degree())))
print(f"  All 392 8v (e=16..19) cores + max pendants (C subsetneq E): best |C| = {best8[0]}, detail={best8[1]} ({time.time()-t0:.2f}s)", flush=True)

print("\n=== Non-2K2-free bridge search: G4(2)/G4(3)-like K_a + shared leaves + non-C edges inside W ===", flush=True)
# Test K_a + b shared leaves (each adj to subset of K_a) + non-C edges inside W (creating triangles/K4 in W?):
# Actually test ALL K_a (a=3..6) + r cliques K_t attached to subsets of K_a with max pendants!
# E.g. K_4 + 6 triangles attached to 6 pairs of K_4 = G4(2) (40 edges); can we attach K_4s or K_3s + non-C bridges?
best_g4 = (0, None)
for a in range(3, 8):
    # attach t disjoint cliques K_b, each joined to a subset of size s of K_a (so each K_a vertex gets r attachments)
    for s in range(1, a + 1):
        for b in range(1, 5):
            # degree of each vertex in K_b: (b-1) + s <= D
            if b - 1 + s > D: continue
            # max disjoint attachments of size b hitting subsets of K_a of size s without C8:
            # A cycle using K_a and attachments alternates K_a - att - K_a: each attachment of size b can supply a path of length 1..b inside it (contributing 2..b+1 edges between two K_a vertices!).
            # Even simpler: build actual graph with balanced subsets of size s from K_a up to deg <= D!
            subs = list(itertools.combinations(range(a), s))
            for mult in range(1, 6):
                # greedily add attachments cycling through subs while deg <= D and C8-free
                G = nx.complete_graph(a)
                cur = a
                C_edges = list(G.edges())
                for k_idx in range(len(subs) * mult):
                    sub = subs[k_idx % len(subs)]
                    if any(G.degree(u) + b > D for u in sub): continue
                    new_vs = list(range(cur, cur + b))
                    G2 = G.copy()
                    for x, y in itertools.combinations(new_vs, 2): G2.add_edge(x, y)
                    for u in sub:
                        for x in new_vs: G2.add_edge(u, x)
                    adj2 = [set(G2.neighbors(i)) for i in range(G2.number_of_nodes())]
                    if is_c8_free_adj(adj2):
                        G = G2
                        cur += b
                        # Edges from sub to new_vs are ALL in C if every pair of distinct sub's is connected in K_a (which is a clique -> YES!!).
                        # Wait: an edge inside new_vs (b >= 2) is strong with an edge in another attachment ONLY if the two attachments' sub's have an edge between them — since K_a is a clique, wait: u1-v1 and w1-w2 (inside new_vs2): w1,w2 adj to sub2, u1 in K_a adj to sub2, STILL NOT adj to w1,w2 unless sub2 meets u1!
                        # So edges INSIDE new_vs are NOT strong with pendants at u outside sub! Only edges touching K_a are universally strong, UNLESS s == a (then every w in new_vs is adj to ALL of K_a!).
                # Compute exact max strong clique in G (allowing C subsetneq E(G)!)
                EG = list(G.edges())
                if len(EG) <= best_g4[0]: continue
                # fast exact upper bound: edges touching K_a + max strong subset of remaining edges compatible with K_a-edges
                ka_edges = [e for e in EG if e[0] < a or e[1] < a]
                # add pendants at K_a up to degree D!
                pend = sum(D - G.degree(u) for u in range(a))
                # Any edge inside an attachment (both >= a) is compatible with ALL ka_edges iff its endpoints are adj to ALL vertices of K_a that have degree > a-1 (i.e. incident to ka_edges or pendants).
                # Since every u in K_a gets degree D (via pendants if needed), an inner edge xy is compatible with ALL pendants at K_a iff {x,y} covers K_a, i.e. s == a.
                tot = len(ka_edges) + pend
                if s == a:
                    # Wait: inner edges of TWO different attachments are non-adjacent to each other (2K2)! So at most ONE attachment's inner edges can be in C!
                    tot += b * (b - 1) // 2
                if tot > best_g4[0]:
                    best_g4 = (tot, (a, s, b, mult, cur, len(ka_edges), pend))
print(f"  Generalized K_a + balanced K_b-attachments + pendants (C subsetneq E): best |C| = {best_g4[0]}, detail={best_g4[1]}", flush=True)
