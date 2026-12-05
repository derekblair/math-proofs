# Neon brainstorm/plan, not a proof; native review pending
"""Section (0) part 2: 7-vertex 2K2-free blowups, ruin-and-recreate local search, and CEGAR PySAT checks at Delta=9."""

import itertools
import random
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

def find_c8_adj(adj):
    N = len(adj)
    for u in range(N):
        nbrs = [w for w in adj[u] if w > u]
        if len(nbrs) < 2:
            continue
        nbr_set = set(nbrs)
        for w1 in nbrs:
            stack = [(w1, (1 << u) | (1 << w1), [u, w1])]
            while stack:
                x, mask, path = stack.pop()
                if len(path) == 7:
                    for y in adj[x]:
                        if y in nbr_set and y > w1 and not ((mask >> y) & 1):
                            return path + [y]
                    continue
                for y in adj[x]:
                    if y > u and not ((mask >> y) & 1):
                        stack.append((y, mask | (1 << y), path + [y]))
    return None

def has_path7(adj, u, v):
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

print("=== PART 1: Blow-ups of ALL connected 2K2-free graphs on 7 vertices ===")
t0 = time.time()
atlas7 = [g for g in graph_atlas_g() if g.number_of_nodes() == 7 and nx.is_connected(g) and is_2k2_free(g)]
print(f"Found {len(atlas7)} connected 2K2-free graphs on 7 vertices.")

best7 = (0, None)
for H in atlas7:
    k = 7
    edges_H = list(H.edges())
    nbrs_H = [list(H.neighbors(i)) for i in range(k)]
    # quick upper bound: even with max deg 9, if all parts=1 that's |E(H)| <= 21
    # order vertices by descending degree
    order = sorted(range(k), key=lambda i: -len(nbrs_H[i]))
    s = [0] * k
    def rec(idx):
        global best7
        if idx == k:
            for i in range(k):
                if sum(s[j] for j in nbrs_H[i]) > D:
                    return
            m = sum(s[u] * s[v] for u, v in edges_H)
            if m <= best7[0]:
                return
            off = [0]
            for x in s: off.append(off[-1] + x)
            N = off[-1]
            adj = [set() for _ in range(N)]
            for u, v in edges_H:
                for a in range(off[u], off[u+1]):
                    for b in range(off[v], off[v+1]):
                        adj[a].add(b); adj[b].add(a)
            if is_c8_free_adj(adj):
                best7 = (m, (edges_H, list(s)))
            return
        v = order[idx]
        ub = D
        for u in nbrs_H[v]:
            used = sum(s[w] for w in nbrs_H[u] if s[w] > 0)
            unset = sum(1 for w in nbrs_H[u] if s[w] == 0 and w != v)
            ub = min(ub, D - used - unset)
        if ub < 1:
            return
        for val in range(ub, 0, -1):
            s[v] = val
            # quick C8 pruning: if sum(s) >= 8 and current partial subgraph already has C8? (skip for speed, only small)
            rec(idx + 1)
        s[v] = 0
    rec(0)

print(f"Best independent-set blow-up of 7-vertex 2K2-free graph: |C|={best7[0]} in {time.time()-t0:.1f}s")
if best7[1]:
    print("  sizes:", best7[1][1], "edges:", best7[1][0])

print("\n=== PART 2: G_4^(t) verification & Ruin-and-Recreate Local Search ===")
# Build G_4^(2) explicitly: K_4 on 0..3, I_2 on 4..5, I_5 on 6..10, 4 pendants on each of 0..3 (16 vertices -> total 27 vertices)
def make_g4_2():
    G = nx.Graph()
    for a, b in itertools.combinations(range(4), 2): G.add_edge(a, b)
    for a in range(4):
        for b in range(4, 6): G.add_edge(a, b)
    for b in range(4, 6):
        for i in range(6, 11): G.add_edge(b, i)
    nxt = 11
    for a in range(4):
        for _ in range(4):
            G.add_edge(a, nxt); nxt += 1
    return G

g42 = make_g4_2()
print(f"G_4^(2): n={g42.number_of_nodes()}, m={g42.number_of_edges()}, maxdeg={max(d for _,d in g42.degree())}, C8-free={is_c8_free(g42)}, 2K2-free={is_2k2_free(g42)}")

def run_lns(N, seed, rounds, init_type):
    rng = random.Random(seed)
    adj = [set() for _ in range(N)]
    C = set()
    def addG(u, v): adj[u].add(v); adj[v].add(u)
    def delG(u, v): adj[u].discard(v); adj[v].discard(u)
    def strong_pair(e, f):
        a, b = e; c, d = f
        if a == c or a == d or b == c or b == d: return True
        return (c in adj[a]) or (d in adj[a]) or (c in adj[b]) or (d in adj[b])

    if init_type == 'g4_2':
        for u, v in g42.edges():
            if u < N and v < N:
                addG(u, v); C.add((min(u,v), max(u,v)))
    elif init_type == 'hairy7':
        for a, b in itertools.combinations(range(7), 2): addG(a, b); C.add((a, b))
        nxt = 7
        for a in range(7):
            for _ in range(3):
                if nxt < N: addG(a, nxt); C.add((a, nxt)); nxt += 1
    elif init_type == 'random':
        pass

    E_set = {(u, v) for u in range(N) for v in adj[u] if u < v}
    best = len(C)
    best_E = list(E_set)

    for rd in range(rounds):
        # Ruin: delete k random edges from E_set (and fix C)
        k = rng.randint(2, min(10, max(2, len(E_set))))
        snap_E = set(E_set)
        snap_C = set(C)
        if E_set:
            to_del = rng.sample(tuple(E_set), min(k, len(E_set)))
            for e in to_del:
                delG(*e); E_set.discard(e); C.discard(e)
            # repair C to be a strong clique by greedily dropping conflicting edges
            while True:
                bad_cnt = {}
                Clist = list(C)
                for i in range(len(Clist)):
                    for j in range(i + 1, len(Clist)):
                        if not strong_pair(Clist[i], Clist[j]):
                            bad_cnt[Clist[i]] = bad_cnt.get(Clist[i], 0) + 1
                            bad_cnt[Clist[j]] = bad_cnt.get(Clist[j], 0) + 1
                if not bad_cnt:
                    break
                worst = max(bad_cnt, key=bad_cnt.get)
                C.discard(worst)

        # Recreate: greedily try to add C-edges (and supporting non-C edges)
        # Active vertices + a few fresh ones
        active = [u for u in range(N) if len(adj[u]) > 0]
        if len(active) < 8:
            active = list(range(min(12, N)))
        pool = list(set(active) | set(rng.sample(range(N), min(8, N))))
        cands = [(min(u,v), max(u,v)) for u, v in itertools.combinations(pool, 2) if (min(u,v), max(u,v)) not in E_set]
        rng.shuffle(cands)
        # First add existing non-C edges that are compatible with C
        for e in list(E_set - C):
            if all(strong_pair(e, f) for f in C):
                C.add(e)
        # Now add new G-edges; prioritize those that immediately enter C
        nonC_added = 0
        for u, v in cands[:250]:
            if len(adj[u]) >= D or len(adj[v]) >= D: continue
            if has_path7(adj, u, v): continue
            if all(strong_pair((u, v), f) for f in C):
                addG(u, v); E_set.add((u, v)); C.add((u, v))
            elif nonC_added < 3 and rng.random() < 0.08:
                addG(u, v); E_set.add((u, v)); nonC_added += 1
                # re-check non-C edges
                for e in list(E_set - C):
                    if all(strong_pair(e, f) for f in C):
                        C.add(e)

        if len(C) > best:
            best = len(C); best_E = list(E_set)
            if best >= 43:
                return best, best_E
        elif len(C) < len(snap_C) and rng.random() > 0.15:
            # revert
            for u in range(N): adj[u].clear()
            for u, v in snap_E: addG(u, v)
            E_set = snap_E; C = snap_C

    return best, best_E

t1 = time.time()
for N, seed, init in [(28, 1, 'g4_2'), (30, 2, 'g4_2'), (32, 3, 'hairy7'), (30, 4, 'random'), (24, 5, 'random'), (20, 6, 'random')]:
    b, _ = run_lns(N, seed, 800, init)
    print(f"LNS N={N:2d} init={init:7s} -> best |C|={b}")
print(f"LNS done in {time.time()-t1:.1f}s")

print("\n=== PART 3: CEGAR PySAT check on tight (7,0) barrier shapes with |W| <= 10, target |C| >= 43 ===")
# Fix U = 0..6 with G[U] = K_7 - F (for several tough F: K_4+3K_1, K_4+K_2+K_1, K_5+2K_1, K_3+K_3+K_1, K_2 v 3K_1 + K_2)
# Allow W = 7..7+Wsz-1. Variables: G-edges between U and W (x_{u,w}), C-edges between U and W (c_{u,w} -> x_{u,w}),
# G-edges inside W (y_{w1,w2}). C inside U = all G-edges inside U (maximal).
# Target: e(G[U]) + sum c_{u,w} >= 43.
# Constraints:
# 1. deg_G(u) <= 9 for u in U; deg_G(w) <= 9 for w in W.
# 2. Strong clique:
#    - C-edge inside U vs C-edge (u,w): automatic if u~v1 or u~v2; if u not adj v1 and u not adj v2 for uv in G[U], then w~v1 or w~v2.
#    - Two C-edges (u1, w1) and (u2, w2) with u1!=u2, w1!=w2 and u1 not adj u2 in G[U]: need x_{u1,w2} or x_{u2,w1} or y_{w1,w2}!
# 3. C8-free: added lazily via CEGAR!
def cegar_70(name, GU_edges, Wsz, target=43, max_iters=300):
    t_s = time.time()
    GU = {tuple(sorted(e)) for e in GU_edges}
    degU = [sum(1 for e in GU if u in e) for u in range(7)]
    need_uw = target - len(GU)
    # Var ids
    vid = 1
    xvar = {}
    cvar = {}
    for u in range(7):
        for w in range(Wsz):
            xvar[(u, w)] = vid; vid += 1
            cvar[(u, w)] = vid; vid += 1
    yvar = {}
    for w1 in range(Wsz):
        for w2 in range(w1 + 1, Wsz):
            yvar[(w1, w2)] = vid; vid += 1
    top = vid - 1

    clauses = []
    # c -> x
    for k in xvar:
        clauses.append([-cvar[k], xvar[k]])
    # degree <= 9 for u in U
    for u in range(7):
        cap = D - degU[u]
        lits = [xvar[(u, w)] for w in range(Wsz)]
        if cap < len(lits):
            cnf = CardEnc.atmost(lits=lits, bound=cap, top_id=top, encoding=EncType.seqcounter)
            clauses.extend(cnf.clauses); top = cnf.nv
    # degree <= 9 for w in W
    for w in range(Wsz):
        lits = [xvar[(u, w)] for u in range(7)] + [yvar[(min(w,w2), max(w,w2))] for w2 in range(Wsz) if w2 != w]
        if D < len(lits):
            cnf = CardEnc.atmost(lits=lits, bound=D, top_id=top, encoding=EncType.seqcounter)
            clauses.extend(cnf.clauses); top = cnf.nv
    # sum c_{u,w} >= need_uw
    all_c = list(cvar.values())
    cnf = CardEnc.atleast(lits=all_c, bound=need_uw, top_id=top, encoding=EncType.seqcounter)
    clauses.extend(cnf.clauses); top = cnf.nv

    # Strong clique: C-edge in U vs C-edge (u,w)
    # Wait: C_in could be a subset of GU, wait: we want max |C|, so let C_in also be variables?
    # Actually let's make C_in variables too (e_in -> GU), so we don't accidentally over-constrain!
    # Wait: if we just check sum_{e in GU} cin_e + sum c_{u,w} >= target:
    # Let's redo slightly cleanly:
    cin = {}
    for e in sorted(GU):
        top += 1; cin[e] = top
    # Replace cardinality constraint cleanly:
    clauses = []
    for k in xvar:
        clauses.append([-cvar[k], xvar[k]])
    for u in range(7):
        cap = D - degU[u]
        lits = [xvar[(u, w)] for w in range(Wsz)]
        if cap < len(lits):
            cnf = CardEnc.atmost(lits=lits, bound=cap, top_id=top, encoding=EncType.seqcounter)
            clauses.extend(cnf.clauses); top = cnf.nv
    for w in range(Wsz):
        lits = [xvar[(u, w)] for u in range(7)] + [yvar[(min(w,w2), max(w,w2))] for w2 in range(Wsz) if w2 != w]
        if D < len(lits):
            cnf = CardEnc.atmost(lits=lits, bound=D, top_id=top, encoding=EncType.seqcounter)
            clauses.extend(cnf.clauses); top = cnf.nv
    cnf = CardEnc.atleast(lits=list(cin.values()) + list(cvar.values()), bound=target, top_id=top, encoding=EncType.seqcounter)
    clauses.extend(cnf.clauses); top = cnf.nv

    # Strong clique: two C-edges in GU
    GUlist = sorted(GU)
    for i in range(len(GUlist)):
        a, b = GUlist[i]
        for j in range(i + 1, len(GUlist)):
            c, d = GUlist[j]
            if len({a,b,c,d}) == 4:
                if not any(tuple(sorted((p, q))) in GU for p in (a,b) for q in (c,d)):
                    clauses.append([-cin[(a,b)], -cin[(c,d)]])
    # Strong clique: cin(a,b) and cvar(u,w)
    for (a, b) in GUlist:
        for u in range(7):
            if u in (a, b) or tuple(sorted((u, a))) in GU or tuple(sorted((u, b))) in GU:
                continue
            for w in range(Wsz):
                clauses.append([-cin[(a,b)], -cvar[(u,w)], xvar[(a,w)], xvar[(b,w)]])
    # Strong clique: cvar(u1, w1) and cvar(u2, w2)
    for u1 in range(7):
        for u2 in range(u1 + 1, 7):
            if (u1, u2) in GU:
                continue
            for w1 in range(Wsz):
                for w2 in range(Wsz):
                    if w1 == w2: continue
                    clauses.append([-cvar[(u1,w1)], -cvar[(u2,w2)], xvar[(u1,w2)], xvar[(u2,w1)], yvar[(min(w1,w2), max(w1,w2))]])

    # Symmetry breaking on W: sort by degree? No, just lexicographic or none for small Wsz
    with Solver(name='cadical195', bootstrap_with=clauses) as solver:
        for it in range(max_iters):
            if not solver.solve():
                print(f"CEGAR {name:18s} W={Wsz:2d} target={target}: UNSAT in {it} C8-cuts ({time.time()-t_s:.2f}s)")
                return "UNSAT"
            model = set(l for l in solver.get_model() if l > 0)
            N = 7 + Wsz
            adj = [set() for _ in range(N)]
            for a, b in GU: adj[a].add(b); adj[b].add(a)
            for (u, w), v in xvar.items():
                if v in model: adj[u].add(7 + w); adj[7 + w].add(u)
            for (w1, w2), v in yvar.items():
                if v in model: adj[7 + w1].add(7 + w2); adj[7 + w2].add(7 + w1)
            cyc = find_c8_adj(adj)
            if cyc is None:
                csize = sum(1 for v in cin.values() if v in model) + sum(1 for v in cvar.values() if v in model)
                print(f"!!! CEGAR {name} W={Wsz}: SAT C8-FREE |C|={csize} !!!")
                return "SAT"
            # Block this C8
            clause = []
            for i in range(8):
                a, b = cyc[i], cyc[(i + 1) % 8]
                if a > b: a, b = b, a
                if a < 7 and b < 7:
                    pass # fixed GU edge
                elif a < 7 and b >= 7:
                    clause.append(-xvar[(a, b - 7)])
                else:
                    clause.append(-yvar[(a - 7, b - 7)])
            solver.add_clause(clause)
        print(f"CEGAR {name:18s} W={Wsz:2d} target={target}: TIMEOUT after {max_iters} C8-cuts ({time.time()-t_s:.2f}s)")
        return "TIMEOUT"

# Test tough G[U] shapes from K4D10 (7,0) and K4D9 candidates
shapes = [
    ("K4+3K1", list(itertools.combinations(range(4), 2))),
    ("K4+K2+K1", list(itertools.combinations(range(4), 2)) + [(4, 5)]),
    ("K5+2K1", list(itertools.combinations(range(5), 2))),
    ("K3+K3+K1", [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)]),
    ("K2v3K1+K2", [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(5,6)]),
    ("K3+P3+K1", [(1,2),(1,3),(2,3),(4,5),(4,6)]),
]
for name, edges in shapes:
    cegar_70(name, edges, Wsz=9, target=43, max_iters=250)
