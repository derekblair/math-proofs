# Neon brainstorm/plan, not a proof; native review pending
"""Section (1) computations: Delta=9 cell table, strong-clique long cycle test, and U-abstractions."""

import itertools
import time
from networkx.generators.atlas import graph_atlas_g
from pysat.solvers import Solver

D = 9
TGT = 7 * (D - 3) # 42
NEED = TGT + 1    # 43

print(f"=== 1. CELL TABLE AT Delta = {D} (target <= {TGT}, need >= {NEED}) ===")
# Unconstrained ex(n, C8) for n = 1..15:
# {1:0, 2:1, 3:3, 4:6, 5:10, 6:15, 7:21, 8:22, 9:24, 10:27, 11:31, 12:36, 13:42, 14:43, 15:45}
htrue = {0:0, 1:3, 2:10, 3:21, 4:24, 5:31, 6:42, 7:45}
# Dense-free (no 7-set with >=18 C-edges) U2(2t+1) with CH(9..13) + K7C (Lean K4D10M.Ladder):
# U2(3)=3, U2(5)=10, U2(7)=17, U2(9)=23, U2(11)=30 (29 with D<=9 since K6.K6 has deg 10!), U2(13)=36, U2(15)<=48 (CH13) or <=45 (true ex)
hlad_ch13 = {0:0, 1:3, 2:10, 3:17, 4:23, 5:29, 6:36, 7:48}
# With CH(14): U2(14)=39 -> U2(15) <= 45 (true ex(15)=45; min-deg deletion gives 45)
hlad_ch14 = {0:0, 1:3, 2:10, 3:17, 4:23, 5:29, 6:36, 7:45}
# Note: with D<=9 and unconstrained C8-free (not dense-free):
hd9 = {0:0, 1:3, 2:10, 3:21, 4:24, 5:30, 6:39, 7:45} # n=15 <= 45

def parts(n, m=None):
    m = m or n
    if n == 0:
        yield []
        return
    for k in range(min(n, m), 0, -1):
        for p in parts(n - k, k):
            yield [k] + p

def best(T, h):
    return max((sum(h[t] for t in p), p) for p in parts(T)) if T > 0 else (0, [])

print(f"{'(u,T)':6s} | {'D*u+true':14s} | {'D*u+hd9':14s} | {'D*u+lad(CH13)':18s} | {'need e(H-U) [eU=0]':18s} | status")
print("-" * 92)
open_cells = []
for u in range(0, 8):
    for T in range(0, 8 - u):
        bt, pt = best(T, htrue)
        bd, pd = best(T, hd9)
        bl, pl = best(T, hlad_ch13)
        Bt = D * u + bt
        Bd = D * u + bd
        Bl = D * u + bl
        need_eout = NEED - D * u
        if Bt <= TGT:
            st = "NAIVE-OK"
        elif Bl <= TGT:
            st = "K7C+LADDER-OK"
        else:
            st = "OPEN"
            open_cells.append((u, T, Bt, Bd, Bl, need_eout))
        print(f"({u},{T})  | {Bt:3d} {str(pt):10s} | {Bd:3d} {str(pd):10s} | {Bl:3d} {str(pl):14s} | {need_eout:18d} | {st}")

print(f"\nTotal cells with |U|+T<=7: {sum(8-u for u in range(8))}. Naive-OK: {sum(1 for u in range(8) for T in range(8-u) if D*u+best(T,htrue)[0]<=TGT)}.")
print(f"K7C+Ladder-OK (closed without cell search): {sum(1 for u in range(8) for T in range(8-u) if D*u+best(T,htrue)[0]>TGT and D*u+best(T,hlad_ch13)[0]<=TGT)}.")
print(f"Open cells ({len(open_cells)}): {[(u,T) for u,T,*_ in open_cells]}")

print("\n=== 2. STRONG-CLIQUE LONG CYCLE TEST (L = 9..15): Can a C8-free graph contain a strong-clique C_L? ===")
def find_c8_list(adj, L):
    # find any C8 in graph on 0..L-1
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
                            return path + [y]
                    continue
                for y in adj[x]:
                    if y > u and not ((mask >> y) & 1):
                        stack.append((y, mask | (1 << y), path + [y]))
    return None

for L in range(9, 16):
    t0 = time.time()
    # Variables: edges (u,v) with u < v in 0..L-1
    xvar = {}
    vid = 1
    for u in range(L):
        for v in range(u + 1, L):
            xvar[(u, v)] = vid; vid += 1
    clauses = []
    # Cycle edges forced true
    cyc_edges = set()
    for i in range(L):
        a, b = i, (i + 1) % L
        if a > b: a, b = b, a
        cyc_edges.add((a, b))
        clauses.append([xvar[(a, b)]])
    # Strong clique: for every two vertex-disjoint cycle edges (i, i+1) and (j, j+1) that aren't already joined by a cycle edge
    for i in range(L):
        a, b = i, (i + 1) % L
        for j in range(i + 2, L):
            c, d = j, (j + 1) % L
            if len({a, b, c, d}) < 4: continue
            # check if already joined by cycle edge
            pairs = [tuple(sorted((p, q))) for p in (a, b) for q in (c, d)]
            if any(p in cyc_edges for p in pairs): continue
            clauses.append([xvar[p] for p in pairs])
    # Also test WITH and WITHOUT Delta <= 9? First WITHOUT Delta!
    with Solver(name='cadical195', bootstrap_with=clauses) as solver:
        iters = 0
        sat_model = None
        while iters < 2000:
            if not solver.solve():
                break
            pos = {l for l in solver.get_model() if l > 0}
            adj = [set() for _ in range(L)]
            for (u, v), var in xvar.items():
                if var in pos: adj[u].add(v); adj[v].add(u)
            c8 = find_c8_list(adj, L)
            if c8 is None:
                sat_model = (sum(len(s) for s in adj)//2, max(len(s) for s in adj), [e for e, v in xvar.items() if v in pos and e not in cyc_edges])
                break
            cl = []
            for idx in range(8):
                a, b = c8[idx], c8[(idx + 1) % 8]
                if a > b: a, b = b, a
                if (a, b) not in cyc_edges:
                    cl.append(-xvar[(a, b)])
            solver.add_clause(cl)
            iters += 1
        if sat_model is None and iters < 2000:
            print(f"  L={L:2d}: IMPOSSIBLE (NO C8-free graph contains a strong-clique C_{L}!) in {iters} C8-cuts ({time.time()-t0:.2f}s)")
        elif sat_model is not None:
            print(f"  L={L:2d}: EXISTS! |E|={sat_model[0]}, maxdeg={sat_model[1]}, chords={sat_model[2][:10]} ({iters} cuts, {time.time()-t0:.2f}s)")
        else:
            print(f"  L={L:2d}: hit 2000 cuts ({time.time()-t0:.2f}s)")

print("\n=== 3. WEIGHT-8 / SDR ABSTRACTIONS AT Delta = 9 (and comparison with Delta = 10) ===")
def run_wud(D_val, u, eout, print_sample=False):
    cyc = []
    for L in range(3, u + 1):
        for S in itertools.combinations(range(u), L):
            for p in itertools.permutations(S[1:]):
                if p[0] < p[-1]: cyc.append((S[0],) + p)
    def ok(F, n):
        for c in cyc:
            L = len(c)
            es = [(min(c[i], c[(i+1)%L]), max(c[i], c[(i+1)%L])) for i in range(L)]
            fe = [e for e in es if e in F]
            if L + len(fe) != 8: continue
            r = sorted(max(0, min(n[a], n[b]) - 2) for a, b in fe)
            if all(r[i] >= i + 1 for i in range(len(r))): return True
        return False
    bad = 0; badF = set(); samples = []
    for gi, g in enumerate(graph_atlas_g()):
        if g.number_of_nodes() != u: continue
        if u == 7 and eout == 0 and g.number_of_edges() == 0: continue # F nonempty for (7,0)
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        dF = [g.degree(x) for x in range(u)]
        cap = [min(D_val, D_val - (u - 1) + dF[x]) for x in range(u)]
        need = 7 * (D_val - 3) + 1 - (u * (u - 1) // 2 - len(F)) - eout
        if sum(cap) < need: continue
        def rec(i, rem, cur):
            nonlocal bad
            if i == u:
                if rem == 0 and not ok(F, cur):
                    bad += 1; badF.add(gi)
                    if len(samples) < 5: samples.append((gi, sorted(F), cur))
                return
            lo = max(0, rem - sum(cap[i+1:]))
            hi = min(cap[i], rem)
            for v in range(lo, hi + 1):
                rec(i + 1, rem - v, cur + [v])
        rec(0, max(need, 0), [])
    if print_sample and samples:
        print(f"  samples: {samples[:3]}")
    return bad, len(badF)

for u, eouts in [
    (7, [0]),
    (6, [0, 1, 2, 3]),
    (5, [0, 1, 2, 3, 4, 5, 6, 7]),
    (4, list(range(0, 18))),
    (3, list(range(10, 22))),
]:
    print(f"\n--- u = {u} at Delta = 9 ---")
    for e in eouts:
        t0 = time.time()
        b9, f9 = run_wud(9, u, e)
        b10, f10 = run_wud(10, u, e) if (u < 7 or e == 0) else (-1, -1)
        print(f"  u={u} eout={e:2d}: D=9 -> bad={b9:6d} ({f9:3d} F-cls) | D=10 -> bad={b10:6d} ({f10:3d} F-cls) [{time.time()-t0:.2f}s]", flush=True)
