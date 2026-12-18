import sys, itertools
sys.dont_write_bytecode = True

# 1. Exact Turan numbers ex(n, C6) for n = 1..9 (and check n=10, 11 bounds)
# Wait: for n=6, 7, 8, let's check exact ex(n, C6) via quick PySAT!
from pysat.solvers import Solver
sys.path.insert(0, '/workspace/research/STRC6')
import cegar_d4 as cg

def check_c6free_max_edges(n, m_target, max_deg=None, strong_clique=False):
    """Check via PySAT + CEGAR whether a C6-free graph on n vertices with >= m_target edges exists."""
    def ev(u, v): return (u * n + v + 1) if u < v else (v * n + u + 1)
    edges = [(u, v) for u in range(n) for v in range(u + 1, n)]
    cl = []
    top = n * n + 1
    c, top = cg.at_least_seq([ev(u, v) for u, v in edges], m_target, top)
    cl.extend(c)
    if max_deg is not None:
        for u in range(n):
            lits = [ev(u, v) for v in range(n) if v != u]
            c, top = cg.at_most_seq(lits, max_deg, top)
            cl.extend(c)
    if strong_clique:
        for i in range(len(edges)):
            a, b = edges[i]
            for j in range(i + 1, len(edges)):
                x, y = edges[j]
                if a != x and a != y and b != x and b != y:
                    cl.append([-ev(a, b), -ev(x, y), ev(a, x), ev(a, y), ev(b, x), ev(b, y)])
    # Symmetry break: deg(0) >= deg(1) ... too lazy, just break on n<=8 directly (instant)
    cuts = 0
    with Solver(name="cadical195", bootstrap_with=cl) as s:
        while True:
            if not s.solve():
                return False, cuts, None
            pos = {l for l in s.get_model() if l > 0}
            adj = [[] for _ in range(n)]
            es = []
            for u, v in edges:
                if ev(u, v) in pos:
                    adj[u].append(v); adj[v].append(u); es.append((u, v))
            cy = cg.find_c6_cycles(adj, n, limit=50)
            if not cy:
                return True, cuts, es
            for cyc in cy:
                cl_c = [-ev(cyc[k], cyc[(k+1)%6]) for k in range(6)]
                s.add_clause(cl_c); cuts += 1

print("=== Exact ex(n, C6) and max C6-free 2K2-free edges (with optional max_deg=7) ===")
for n, m_lo in [(6, 11), (7, 12), (8, 15)]:
    for m in range(m_lo, m_lo + 4):
        sat, cuts, es = check_c6free_max_edges(n, m, max_deg=7, strong_clique=False)
        print(f"  n={n} m={m} (D<=7, any C6-free): {'SAT' if sat else 'UNSAT'} (cuts={cuts})")
        if not sat: break

# Check exact C6-free STRONG CLIQUE (2K2-free) on n=6, 7, 8, 9 (for |U|=0,1,2 at D=7!)
print("\n=== Max C6-free 2K2-free (H=G) on n=6..9 with D<=7 ===")
for n, m_start in [(6, 11), (7, 12), (8, 14), (9, 17)]:
    for m in range(m_start, m_start + 3):
        sat, cuts, es = check_c6free_max_edges(n, m, max_deg=7, strong_clique=True)
        print(f"  n={n} m={m} (D<=7, 2K2-free C6-free): {'SAT' if sat else 'UNSAT'} (cuts={cuts})")
        if not sat: break

# 2. Check |U|=4 at D=6 with our exact (A)-(D) P3-killer + |E(C0)| in {0,1,2}
def all_canonical_graphs(n):
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    seen = set(); canon = []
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

def has_p3_edge(m1, m2):
    return (((m1 & 1) and (m2 & 2)) or ((m1 & 2) and (m2 & 1)) or
            ((m1 & 2) and (m2 & 4)) or ((m1 & 4) and (m2 & 2)))

g4 = all_canonical_graphs(4)
pop = [bin(m).count("1") for m in range(8)]
print("\n=== |U|=4 at D=6 (T=21) survivors by |E(C0)| in {0, 1, 2} ===")
for eC0 in (0, 1, 2):
    D = 6; budget = 9 + eC0 - D  # 3, 4, 5
    c_max = 0 if eC0 == 0 else (2 if eC0 == 1 else 3)
    surv = 0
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
        gp4 = [(a,b,c,d) for a,b,c,d in itertools.permutations(range(4), 4) if b in adj[a] and c in adj[b] and d in adj[c]]
        k2u = [(a,b,u) for a in range(4) for b in adj[a] for u in range(4) if u not in (a,b) and u not in adj[b]]
        twok2_one = [(a1,b1,a2,b2) for a1 in range(4) for b1 in adj[a1]
                     for a2 in range(4) if a2 not in (a1,b1) and a2 not in adj[a1]
                     for b2 in adj[a2] if b2 not in (a1,b1)]
        for e in enum_e4(rem_e):
            for cvec in itertools.product(range(c_max + 1), repeat=4):
                g = [deg[i] + cvec[i] + e[i] for i in range(4)]
                def lb(u, v): return D - max(g[u], g[v]) - 1
                killed = False
                for c, a, b in cp3:
                    lca, lcb = lb(c, a), lb(c, b)
                    if lca + lcb - (D - deg[c] - cvec[c]) >= 1 and min(lca, lcb) >= 2 and max(lca, lcb) >= 3: killed = True; break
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
                if eC0 < 2:
                    surv += 1; continue
                masks_for = [[m for m in range(8) if pop[m] == cvec[i]] for i in range(4)]
                act_ne = [(u, v) for u in range(4) for v in range(u+1, 4) if v not in adj[u] and lb(u, v) >= 1]
                any_ok = False
                for ms in itertools.product(*masks_for):
                    ok = True
                    for u, v in act_ne:
                        if ((ms[u] & 1) and (ms[v] & 4)) or ((ms[u] & 4) and (ms[v] & 1)): ok = False; break
                    if not ok: continue
                    for a, w, b in gp3:
                        if ((ms[a] & 1) and (ms[b] & 4)) or ((ms[a] & 4) and (ms[b] & 1)): ok = False; break
                    if not ok: continue
                    c_q = sum(1 for u in range(4) if (ms[u] & 2))
                    for u in range(4):
                        if ms[u] == 0 and deg[u] + e[u] < 1 + c_q: ok = False; break
                    if not ok: continue
                    for a, b, c, d in gp4:
                        if has_p3_edge(ms[a], ms[d]): ok = False; break
                    if not ok: continue
                    for a1, b1, a2, b2 in twok2_one:
                        if lb(a1, a2) >= 1 and (ms[b1] & ms[b2]): ok = False; break
                    if not ok: continue
                    for a, b, u in k2u:
                        if lb(b, u) >= 1 and has_p3_edge(ms[a], ms[u]): ok = False; break
                    if not ok: continue
                    for a, w, b in gp3:
                        u = ({0,1,2,3} - {a,w,b}).pop()
                        if u not in adj[a] and lb(a, u) >= 1 and (ms[b] & ms[u]): ok = False; break
                        if u not in adj[b] and lb(b, u) >= 1 and (ms[a] & ms[u]): ok = False; break
                    if ok:
                        any_ok = True; break
                if any_ok: surv += 1
    print(f"  D=6 |U|=4 |E(C0)|={eC0}: surviving tuples = {surv}")
