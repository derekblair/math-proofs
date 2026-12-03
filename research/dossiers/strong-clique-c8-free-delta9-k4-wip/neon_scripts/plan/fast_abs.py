# Neon brainstorm/plan, not a proof; native review pending
"""Fast Delta=9 abstraction sweep: C_15 strong-clique test + exact w70d/w6d/w5/q52/wud/ext43 counts."""

import itertools
import time
from networkx.generators.atlas import graph_atlas_g
from pysat.solvers import Solver

D = 9

# --- Part 1: Strong-clique C_15 test (multi-C8 cuts) ---
print("=== PART 1: Strong-clique C_15 in C8-free graph (multi-C8 CEGAR) ===")
def find_c8s(adj, L, limit=40):
    res = []
    for u in range(L):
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
                            res.append(path + [y])
                            if len(res) >= limit: return res
                    continue
                for y in adj[x]:
                    if y > u and not ((mask >> y) & 1):
                        stack.append((y, mask | (1 << y), path + [y]))
    return res

for L in [9, 10, 11, 12, 13, 14, 15]:
    t0 = time.time()
    xvar = {}
    vid = 1
    for u in range(L):
        for v in range(u + 1, L):
            xvar[(u, v)] = vid; vid += 1
    clauses = []
    cyc_edges = set()
    for i in range(L):
        a, b = i, (i + 1) % L
        if a > b: a, b = b, a
        cyc_edges.add((a, b))
        clauses.append([xvar[(a, b)]])
    # Pre-forbid chords that immediately create a C8 with the cycle!
    # A chord (u, v) at cycle distance d creates a cycle of length d+1 and L-d+1.
    # If d+1 == 8 (i.e. d == 7) or L-d+1 == 8 (i.e. d == L-7), that chord alone makes a C8!
    for (u, v), var in xvar.items():
        if (u, v) in cyc_edges: continue
        d = min(v - u, L - (v - u))
        if d + 1 == 8 or L - d + 1 == 8:
            clauses.append([-var])
    # Strong clique on cycle edges
    for i in range(L):
        a, b = i, (i + 1) % L
        for j in range(i + 2, L):
            c, d = j, (j + 1) % L
            if len({a, b, c, d}) < 4: continue
            pairs = [tuple(sorted((p, q))) for p in (a, b) for q in (c, d)]
            if any(p in cyc_edges for p in pairs): continue
            clauses.append([xvar[p] for p in pairs])
    with Solver(name='cadical195', bootstrap_with=clauses) as solver:
        rounds = 0; cuts = 0; sat = False
        while rounds < 2000:
            if not solver.solve():
                break
            pos = {l for l in solver.get_model() if l > 0}
            adj = [set() for _ in range(L)]
            for (u, v), var in xvar.items():
                if var in pos: adj[u].add(v); adj[v].add(u)
            cycs = find_c8s(adj, L, limit=50)
            if not cycs:
                sat = True; break
            for c8 in cycs:
                cl = []
                for idx in range(8):
                    a, b = c8[idx], c8[(idx + 1) % 8]
                    if a > b: a, b = b, a
                    if (a, b) not in cyc_edges:
                        cl.append(-xvar[(a, b)])
                solver.add_clause(cl)
                cuts += 1
            rounds += 1
        print(f"  L={L:2d}: {'SAT (EXISTS!)' if sat else ('UNSAT (IMPOSSIBLE)' if rounds < 2000 else 'TIMEOUT')} in {rounds} rounds / {cuts} cuts ({time.time()-t0:.2f}s)", flush=True)

# --- Part 2: Fast weight-8 / SDR abstraction for u = 3..7 ---
print("\n=== PART 2: Fast Weight-8 / SDR Abstraction at Delta = 9 (and Delta = 10) ===")

def all_cycles(u):
    cyc = []
    for L in range(3, u + 1):
        for S in itertools.combinations(range(u), L):
            for p in itertools.permutations(S[1:]):
                if p[0] < p[-1]:
                    c = (S[0],) + p
                    es = tuple((min(c[i], c[(i+1)%L]), max(c[i], c[(i+1)%L])) for i in range(L))
                    cyc.append((L, es))
    return cyc

CYC_CACHE = {u: all_cycles(u) for u in range(3, 8)}
ATLAS = {u: [(gi, g) for gi, g in enumerate(graph_atlas_g()) if g.number_of_nodes() == u] for u in range(3, 8)}

def fast_wud(D_val, u, eout, return_vecs=False):
    # Pre-filter cycles for each F: only those with L + |fe| == 8!
    # Also note: for each such cycle, store the list of F-edges `fe`.
    # Even faster: deduplicate identical `fe` multisets (sorted tuple of edges)!
    cyc_u = CYC_CACHE[u]
    bad = 0; badF = 0; bad_list = []
    for gi, g in ATLAS[u]:
        if u == 7 and eout == 0 and g.number_of_edges() == 0:
            continue
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        dF = [g.degree(x) for x in range(u)]
        cap = [min(D_val, D_val - (u - 1) + dF[x]) for x in range(u)]
        need = 7 * (D_val - 3) + 1 - (u * (u - 1) // 2 - len(F)) - eout
        if sum(cap) < need:
            continue
        # Extract unique F-edge tuples for weight-8 cycles of this F
        fe_set = set()
        for L, es in cyc_u:
            fe = tuple(sorted(e for e in es if e in F))
            if L + len(fe) == 8:
                fe_set.add(fe)
        # Sort by len(fe) ascending (fewer F-edges = easier to satisfy SDR!)
        fe_list = sorted(fe_set, key=len)
        # Suffix sums of cap for tight bounds
        suf = [0] * (u + 1)
        for i in range(u - 1, -1, -1):
            suf[i] = suf[i + 1] + cap[i]

        def ok_fast(n):
            for fe in fe_list:
                k = len(fe)
                if k == 1:
                    a, b = fe[0]
                    if n[a] >= 3 and n[b] >= 3: return True
                elif k == 2:
                    a1, b1 = fe[0]; a2, b2 = fe[1]
                    r1 = n[a1] if n[a1] < n[b1] else n[b1]
                    r2 = n[a2] if n[a2] < n[b2] else n[b2]
                    if r1 > r2: r1, r2 = r2, r1
                    if r1 >= 3 and r2 >= 4: return True
                elif k == 3:
                    r1 = min(n[fe[0][0]], n[fe[0][1]])
                    r2 = min(n[fe[1][0]], n[fe[1][1]])
                    r3 = min(n[fe[2][0]], n[fe[2][1]])
                    if r1 > r2: r1, r2 = r2, r1
                    if r2 > r3: r2, r3 = r3, r2
                    if r1 > r2: r1, r2 = r2, r1
                    if r1 >= 3 and r2 >= 4 and r3 >= 5: return True
                elif k == 4:
                    rs = sorted(min(n[a], n[b]) for a, b in fe)
                    if rs[0] >= 3 and rs[1] >= 4 and rs[2] >= 5 and rs[3] >= 6: return True
                else:
                    rs = sorted(min(n[a], n[b]) for a, b in fe)
                    if all(rs[i] >= i + 3 for i in range(k)): return True
            return False

        f_bad = 0
        cur = [0] * u
        def rec(i, rem):
            nonlocal f_bad
            if i == u:
                if rem == 0 and not ok_fast(cur):
                    f_bad += 1
                    if return_vecs:
                        bad_list.append((gi, sorted(F), tuple(cur), tuple(cap)))
                return
            lo = rem - suf[i + 1]
            if lo < 0: lo = 0
            hi = cap[i] if cap[i] < rem else rem
            for v in range(lo, hi + 1):
                cur[i] = v
                rec(i + 1, rem - v)
        rec(0, max(need, 0))
        if f_bad > 0:
            bad += f_bad
            badF += 1
    return bad, badF, bad_list

for u, eouts in [
    (7, [0]),
    (6, [0, 1, 2, 3]),
    (5, [0, 1, 2, 3, 4, 5, 6, 7]),
    (4, list(range(6, 18))),
    (3, list(range(15, 22))),
]:
    print(f"\n--- u = {u} ---")
    for e in eouts:
        t0 = time.time()
        b9, f9, _ = fast_wud(9, u, e)
        b10, f10, _ = fast_wud(10, u, e)
        print(f"  u={u} eout={e:2d}: D=9 -> bad={b9:6d} ({f9:3d} F-cls) | D=10 -> bad={b10:6d} ({f10:3d} F-cls) [{time.time()-t0:.2f}s]", flush=True)

# --- Part 3: Lemma Q reduction check for (5,2) e_out in 8..10 at Delta = 9 ---
print("\n=== PART 3: (5,2) Lemma-Q reduction at Delta = 9 (e_out in 8..10) ===")
for eout in [8, 9, 10]:
    bad_q = 0; tot_q = 0; bad_q_f = set(); samples = []
    for gi, g in ATLAS[5]:
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        d = [g.degree(x) for x in range(5)]
        cap = [min(D, D - 4 + d[x]) for x in range(5)]
        need = 43 - (10 - len(F)) - eout
        if sum(cap) < need: continue
        G = {x: [y for y in range(5) if y != x and (min(x,y), max(x,y)) not in F] for x in range(5)}
        fe_set = set()
        for L, es in CYC_CACHE[5]:
            fe = tuple(sorted(e for e in es if e in F))
            if L + len(fe) == 8: fe_set.add(fe)
        fe_list = sorted(fe_set, key=len)
        def ok_sdr(n):
            for fe in fe_list:
                rs = sorted(min(n[a], n[b]) for a, b in fe)
                if all(rs[i] >= i + 3 for i in range(len(fe))): return True
            return False
        for n in itertools.product(*[range(c + 1) for c in cap]):
            if sum(n) != need: continue # minimal vectors (monotone in n!)
            tot_q += 1
            okQ = any(n[x] >= 3 and n[z] >= 3 for y in range(5) for x, z in itertools.combinations(G[y], 2))
            if okQ or ok_sdr(n): continue
            bad_q += 1; bad_q_f.add(gi)
            if len(samples) < 5: samples.append((gi, sorted(F), n))
    print(f"  (5,2) Lemma-Q e_out={eout:2d} (D=9): checked(sum=need)={tot_q:5d}, bad={bad_q:4d} ({len(bad_q_f)} F-cls) samples={samples[:3]}")
