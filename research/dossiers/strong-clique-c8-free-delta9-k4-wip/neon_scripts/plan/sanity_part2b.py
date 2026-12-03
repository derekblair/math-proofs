# Neon brainstorm/plan, not a proof; native review pending
"""Section (0) part 2b: G_4^(t) check, ruin-and-recreate LNS, and CEGAR PySAT checks at Delta=9."""

import itertools
import random
import time
import networkx as nx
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

def is_c8_free(G):
    nodes = list(G.nodes())
    idx = {u: i for i, u in enumerate(nodes)}
    adj = [{idx[v] for v in G.neighbors(u)} for u in nodes]
    return is_c8_free_adj(adj)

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

print("=== PART 2: G_4^(t) verification & Ruin-and-Recreate Local Search ===")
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

def make_g4_3():
    G = nx.Graph()
    G.add_edge(0, 1)
    for a in range(2):
        for b in range(2, 5): G.add_edge(a, b)
    for b in range(2, 5):
        for i in range(5, 12): G.add_edge(b, i)
    nxt = 12
    for a in range(2):
        for _ in range(5):
            G.add_edge(a, nxt); nxt += 1
    return G

g42 = make_g4_2()
g43 = make_g4_3()
print(f"G_4^(2) (6D-14): n={g42.number_of_nodes()}, m={g42.number_of_edges()}, maxdeg={max(d for _,d in g42.degree())}, C8-free={is_c8_free(g42)}, 2K2-free={is_2k2_free(g42)}")
print(f"G_4^(3) (5D-7) : n={g43.number_of_nodes()}, m={g43.number_of_edges()}, maxdeg={max(d for _,d in g43.degree())}, C8-free={is_c8_free(g43)}, 2K2-free={is_2k2_free(g43)}")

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

    E_set = {(u, v) for u in range(N) for v in adj[u] if u < v}
    best = len(C)
    best_E = list(E_set)

    for rd in range(rounds):
        k = rng.randint(2, min(10, max(2, len(E_set))))
        snap_E = set(E_set)
        snap_C = set(C)
        if E_set:
            to_del = rng.sample(tuple(E_set), min(k, len(E_set)))
            for e in to_del:
                delG(*e); E_set.discard(e); C.discard(e)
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

        active = [u for u in range(N) if len(adj[u]) > 0]
        if len(active) < 8:
            active = list(range(min(12, N)))
        pool = list(set(active) | set(rng.sample(range(N), min(8, N))))
        cands = [(min(u,v), max(u,v)) for u, v in itertools.combinations(pool, 2) if (min(u,v), max(u,v)) not in E_set]
        rng.shuffle(cands)
        for e in list(E_set - C):
            if all(strong_pair(e, f) for f in C):
                C.add(e)
        nonC_added = 0
        for u, v in cands[:250]:
            if len(adj[u]) >= D or len(adj[v]) >= D: continue
            if has_path7(adj, u, v): continue
            if all(strong_pair((u, v), f) for f in C):
                addG(u, v); E_set.add((u, v)); C.add((u, v))
            elif nonC_added < 3 and rng.random() < 0.08:
                addG(u, v); E_set.add((u, v)); nonC_added += 1
                for e in list(E_set - C):
                    if all(strong_pair(e, f) for f in C):
                        C.add(e)

        if len(C) > best:
            best = len(C); best_E = list(E_set)
            if best >= 43:
                return best, best_E
        elif len(C) < len(snap_C) and rng.random() > 0.15:
            for u in range(N): adj[u].clear()
            for u, v in snap_E: addG(u, v)
            E_set = snap_E; C = snap_C

    return best, best_E

t1 = time.time()
for N, seed, init in [(28, 1, 'g4_2'), (30, 2, 'g4_2'), (32, 3, 'hairy7'), (30, 4, 'random'), (24, 5, 'random'), (20, 6, 'random')]:
    b, _ = run_lns(N, seed, 800, init)
    print(f"LNS N={N:2d} init={init:7s} -> best |C|={b}")
print(f"LNS done in {time.time()-t1:.1f}s")

print("\n=== PART 3: CEGAR PySAT check on tight (7,0) barrier shapes with |W| = 9, target |C| >= 43 ===")
def cegar_70(name, GU_edges, Wsz, target=43, max_iters=300):
    t_s = time.time()
    GU = {tuple(sorted(e)) for e in GU_edges}
    degU = [sum(1 for e in GU if u in e) for u in range(7)]
    vid = 1
    xvar = {}; cvar = {}
    for u in range(7):
        for w in range(Wsz):
            xvar[(u, w)] = vid; vid += 1
            cvar[(u, w)] = vid; vid += 1
    yvar = {}
    for w1 in range(Wsz):
        for w2 in range(w1 + 1, Wsz):
            yvar[(w1, w2)] = vid; vid += 1
    cin = {}
    for e in sorted(GU):
        cin[e] = vid; vid += 1
    top = vid - 1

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

    GUlist = sorted(GU)
    for i in range(len(GUlist)):
        a, b = GUlist[i]
        for j in range(i + 1, len(GUlist)):
            c, d = GUlist[j]
            if len({a,b,c,d}) == 4:
                if not any(tuple(sorted((p, q))) in GU for p in (a,b) for q in (c,d)):
                    clauses.append([-cin[(a,b)], -cin[(c,d)]])
    for (a, b) in GUlist:
        for u in range(7):
            if u in (a, b) or tuple(sorted((u, a))) in GU or tuple(sorted((u, b))) in GU:
                continue
            for w in range(Wsz):
                clauses.append([-cin[(a,b)], -cvar[(u,w)], xvar[(a,w)], xvar[(b,w)]])
    for u1 in range(7):
        for u2 in range(u1 + 1, 7):
            if (u1, u2) in GU:
                continue
            for w1 in range(Wsz):
                for w2 in range(Wsz):
                    if w1 == w2: continue
                    clauses.append([-cvar[(u1,w1)], -cvar[(u2,w2)], xvar[(u1,w2)], xvar[(u2,w1)], yvar[(min(w1,w2), max(w1,w2))]])

    with Solver(name='cadical195', bootstrap_with=clauses) as solver:
        for it in range(max_iters):
            if not solver.solve():
                print(f"CEGAR {name:14s} W={Wsz:2d} target={target}: UNSAT in {it} C8-cuts ({time.time()-t_s:.2f}s)", flush=True)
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
                print(f"!!! CEGAR {name} W={Wsz}: SAT C8-FREE |C|={csize} !!!", flush=True)
                return "SAT"
            clause = []
            for i in range(8):
                a, b = cyc[i], cyc[(i + 1) % 8]
                if a > b: a, b = b, a
                if a < 7 and b < 7:
                    pass
                elif a < 7 and b >= 7:
                    clause.append(-xvar[(a, b - 7)])
                else:
                    clause.append(-yvar[(a - 7, b - 7)])
            solver.add_clause(clause)
        print(f"CEGAR {name:14s} W={Wsz:2d} target={target}: MAX_ITERS({max_iters}) ({time.time()-t_s:.2f}s)", flush=True)
        return "TIMEOUT"

shapes = [
    ("K4+3K1", list(itertools.combinations(range(4), 2))),
    ("K4+K2+K1", list(itertools.combinations(range(4), 2)) + [(4, 5)]),
    ("K5+2K1", list(itertools.combinations(range(5), 2))),
    ("K3+K3+K1", [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)]),
    ("K2v3K1+K2", [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(5,6)]),
    ("K3+P3+K1", [(1,2),(1,3),(2,3),(4,5),(4,6)]),
    ("I7", []),
]
for name, edges in shapes:
    cegar_70(name, edges, Wsz=9, target=43, max_iters=300)
