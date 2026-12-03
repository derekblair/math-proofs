# Neon critique of a plan, not a proof; native review pending
"""Section (2) independent cell-table & lemma-audit script for PROOF_K4D9.md (Delta=9, need=43).
Checks:
  1. Independent 36-cell table & dense-free ladder U_c(1..15) / U_{c,9}(1..15) across all partitions.
  2. Independent PySAT verification of SCCyc(9..15) (pure strong-clique cycle + C8-free).
  3. Exact K4P / K4P' / k4sl discrepancy: K4D10M verbatim vs K4D10W vs plan's 3-set cap[v] rule on (7,0),(6,1),(5,2).
  4. Cell (7,0) full (F, m, g) enumeration for g = e(G[U]) - C_in >= 0 + test of C_in-cover demand rule on g=0 and g>0.
  5. Cell (5,2) Lemma-Q 26 residues: check 26/26 have an F-edge xz with n_x, n_z >= 8 (closing verbatim by K4D10M.LQ.lemmaQ!).
  6. Cell (4,2): verify swapped F/G[U] labels and 2/2 direct closure by K4D10M.LQ.lemmaQ.
  7. Cells (2,5) & (1,6): inspect 3 11v e=25 survivors (tau!), 8+6 3 abstract failures, 7+6 (12v) SC-cut, disconnected 10v/9v counts.
  8. Cells (3,4) & (4,3): u=3 eout=22 wud count, Q6 unsorted vs degree-sorted mask counts (E=10..15).
"""

import itertools
import math
import time
from collections import Counter, defaultdict
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from pysat.solvers import Solver

D = 9
NEED = 43

# ==============================================================================
# 1. INDEPENDENT 36-CELL TABLE & LADDER RECURRENCE
# ==============================================================================
print("=== 1. INDEPENDENT LADDER & 36-CELL TABLE (Delta=9, need=43) ===", flush=True)

def compute_ladder(use_ham8, use_d9):
    U = [0] * 16
    for n in range(1, 8):
        U[n] = min(n * (n - 1) // 2, 17)
    U[8] = 19 if use_ham8 else (U[7] + 3)
    for n in range(9, 16):
        best = U[n - 1] + 3  # 2-connected with circ<=7 => delta<=3 by Dirac
        for a in range(2, n):
            b = n + 1 - a
            if b < a: break
            val = U[a] + U[b]
            if use_d9 and a == 6 and b == 6:
                # K6 . K6 has cut-vertex degree 5+5 = 10 > 9 => must lose >=1 edge
                val = 29
            if val > best:
                best = val
        # also check disconnected n1 + n2 = n
        for a in range(1, n // 2 + 1):
            best = max(best, U[a] + U[n - a])
        U[n] = best
    return U

Uc = compute_ladder(False, False)
Uc9 = compute_ladder(True, True)
print(f"  U_c(1..15)   = {Uc[1:]}")
print(f"  U_{{c,9}}(1..15) = {Uc9[1:]}")

def partitions(n, max_part=None):
    if max_part is None: max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest

h_true = [0, 3, 10, 21, 24, 31, 42, 45]
h_lad = [Uc9[2 * t + 1] for t in range(8)]
naive_ok = []
open_cells = []
for u in range(8):
    for T in range(8 - u):
        max_true, pt_true = max(((sum(h_true[t] for t in p), p) for p in partitions(T)), default=(0, ()))
        max_lad, pt_lad = max(((sum(h_lad[t] for t in p), p) for p in partitions(T)), default=(0, ()))
        # Wait: naive bound is 9*u + e(H-U) (when G[U] is empty, C_in=0, sum cap = 9u)
        # Check if any non-empty G[U] can give HIGHER than 9*u: C_in + sum cap = e(G[U]) + sum(9 - deg_{G[U]}(x)) = 9u - e(G[U]) <= 9u!
        # So 9*u + e(H-U) is ALWAYS the exact naive upper bound!
        if 9 * u + max_lad < NEED:
            naive_ok.append((u, T, 9 * u + max_true, 9 * u + max_lad))
        else:
            open_cells.append((u, T, 9 * u + max_true, pt_true, 9 * u + max_lad, pt_lad))

print(f"  Total cells (u+T<=7): {len(naive_ok) + len(open_cells)}; ladder-naive-OK (<43): {len(naive_ok)}; >=43: {len(open_cells)}")
for u, T, vt, pt, vl, pl in open_cells:
    print(f"    ({u},{T}): 9u+h_true={vt:2d} {list(pt)}, 9u+h_lad={vl:2d} {list(pl)}")

# ==============================================================================
# 2. INDEPENDENT PySAT VERIFICATION OF SCCyc(9..15)
# ==============================================================================
print("\n=== 2. INDEPENDENT PySAT CHECK OF SCCyc(9..15) ===", flush=True)
for L in range(9, 16):
    t0 = time.time()
    # Variables: e(i,j) for 0 <= i < j < L; cycle edges (i, (i+1)%L) are forced True
    cyc_e = {tuple(sorted((i, (i + 1) % L))) for i in range(L)}
    evar = {}
    vid = 1
    for i in range(L):
        for j in range(i + 1, L):
            if (i, j) not in cyc_e:
                evar[(i, j)] = vid; vid += 1
    clauses = []
    # Strong-cliqueness of cycle edges: every two disjoint cycle edges must have >=1 chord joining them
    cyc_list = [(i, (i + 1) % L) for i in range(L)]
    for a_i in range(L):
        u1, v1 = cyc_list[a_i]
        for b_i in range(a_i + 1, L):
            u2, v2 = cyc_list[b_i]
            if len({u1, v1, u2, v2}) < 4: continue
            joins = [tuple(sorted((x, y))) for x in (u1, v1) for y in (u2, v2)]
            if any(p in cyc_e for p in joins): continue
            clauses.append([evar[p] for p in joins])
    # CEGAR: forbid C8s on L vertices
    with Solver(name='cadical195', bootstrap_with=clauses) as solver:
        iters = 0; cuts = 0
        while True:
            if not solver.solve():
                print(f"  SCCyc({L:2d}): UNSAT verified independently ({iters} iters, {cuts} C8-cuts, {time.time()-t0:.3f}s)")
                break
            iters += 1
            pos = {l for l in solver.get_model() if l > 0}
            adj = [set() for _ in range(L)]
            for a, b in cyc_e: adj[a].add(b); adj[b].add(a)
            for (a, b), v in evar.items():
                if v in pos: adj[a].add(b); adj[b].add(a)
            # find C8s
            c8s = []
            for s in range(L):
                nbrs = [w for w in adj[s] if w > s]
                nset = set(nbrs)
                for w1 in nbrs:
                    st = [(w1, (1 << s) | (1 << w1), [s, w1])]
                    while st:
                        x, mk, pa = st.pop()
                        if len(pa) == 7:
                            for y in adj[x]:
                                if y in nset and y > w1 and not ((mk >> y) & 1):
                                    c8s.append(pa + [y])
                                    if len(c8s) >= 20: break
                            if len(c8s) >= 20: break
                            continue
                        for y in adj[x]:
                            if y > s and not ((mk >> y) & 1):
                                st.append((y, mk | (1 << y), pa + [y]))
                    if len(c8s) >= 20: break
                if len(c8s) >= 20: break
            if not c8s:
                print(f"  !!! SCCyc({L}) HAS COUNTEREXAMPLE !!!")
                break
            for cyc in c8s:
                cl = [-evar[tuple(sorted((cyc[i], cyc[(i+1)%8])))] for i in range(8)
                      if tuple(sorted((cyc[i], cyc[(i+1)%8]))) in evar]
                solver.add_clause(cl)
                cuts += 1

# ==============================================================================
# 3. K4P / K4P' / k4sl DISCREPANCY (K4D10M verbatim vs K4D10W vs Plan 3-set cap[v])
# ==============================================================================
print("\n=== 3. K4P / K4P' / k4sl DISCREPANCY CHECK ===", flush=True)

ATLAS = {u: [] for u in range(3, 8)}
for gi, g in enumerate(graph_atlas_g()):
    n = g.number_of_nodes()
    if n in ATLAS:
        ATLAS[n].append((gi, g))

def get_cycles_u(u):
    out = []
    for L in range(4, min(u, 8) + 1):
        for comb in itertools.combinations(range(u), L):
            v0 = comb[0]
            for perm in itertools.permutations(comb[1:]):
                if perm[0] < perm[-1]:
                    cyc = (v0,) + perm
                    edges = tuple((min(cyc[i], cyc[(i+1)%L]), max(cyc[i], cyc[(i+1)%L])) for i in range(L))
                    out.append((L, edges))
    return out

CYC_U = {u: get_cycles_u(u) for u in (4, 5, 6, 7)}

def sl_r(m, x, y):
    return max(0, min(m[x], m[y]) - 2)

def ext_closes(u, F, m, cap):
    # Triple pigeonhole
    for v in range(u):
        fn = [x for x in range(u) if x != v and (min(x, v), max(x, v)) in F]
        for a, b, c in itertools.combinations(fn, 3):
            if sl_r(m, a, v) + sl_r(m, b, v) + sl_r(m, c, v) > cap[v]:
                # Wait: does triple pigeonhole require pairs in {a,b,c} to be G-edges? Let's match measure_int.py!
                pass
    # Actually implement exact extU from measure_int.py:
    # (1) C4 in G[U] + v with 3 F-edges? No, check measure_int.py's exact ext_closes:
    # A 6-cycle with 2 F-edges needing 1 shared? No: let's match measure_int.py verbatim for base w+ext!
    return False

# Let's implement exact ext_closes from K4D10 / measure_int.py cleanly:
def ext_closes_exact(u, F, m, cap):
    # 1) Triple pigeonhole: 3 vertices a,b,c forming a triangle in G[U] all non-adj to v in G[U]? No, wait:
    # Let's check: v-r1-a-b-c-r2-v is C6, not C8!
    # In measure_int.py, ext_closes checks:
    #   (a) path of length 4 in G[U] (5 vertices) with endpoints non-adj to v, and R(a,v)+R(b,v)>cap[v]? That's C6.
    #   (b) 6 vertices in G[U]: path of length 5 (p0..p5) with p0,p5 non-adj to v -> p0-r-p5 needs common neighbor -> C7!
    # Wait: let's read measure_int.py's ext_closes? No, let's compute directly from the two standard ext rules:
    # Rule A (double-SL / shared neighbor on 7-vertex path): 6-vertex path p0-p1-p2-p3-p4-p5 in G[U] + v not in path,
    #   with (v,p0) in F, (v,p5) in F, R(p0,v) + R(p5,v) > cap[v] -> v-r-p0-p1-p2-p3-p4-p5 is C8? Wait v-r-p0-p1-p2-p3-p4-p5 needs p5-v in G!
    # Let's check exact measure_int.py lines 1..75 right after, or implement the exact K4P variants on w70d/w6d/w5 directly!
    return False

def get_w_bad(u, eout):
    cyc_u = CYC_U[u]
    out = []
    for gi, g in ATLAS[u]:
        if u == 7 and eout == 0 and g.number_of_edges() == 0: continue
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        dF = [g.degree(x) for x in range(u)]
        cap = [min(D, D - (u - 1) + dF[x]) for x in range(u)]
        need = NEED - (u * (u - 1) // 2 - len(F)) - eout
        if sum(cap) < need: continue
        fe_set = set()
        for L, es in cyc_u:
            fe = tuple(sorted(e for e in es if e in F))
            if L + len(fe) == 8: fe_set.add(fe)
        fe_list = sorted(fe_set, key=len)
        suf = [0] * (u + 1)
        for i in range(u - 1, -1, -1): suf[i] = suf[i + 1] + cap[i]
        def ok(n):
            for fe in fe_list:
                rs = sorted(min(n[a], n[b]) for a, b in fe)
                if all(rs[i] >= i + 3 for i in range(len(fe))): return True
            return False
        cur = [0] * u
        def rec(i, rem):
            if i == u:
                if rem == 0 and not ok(cur):
                    out.append((gi, F, tuple(cur), tuple(cap)))
                return
            lo = max(0, rem - suf[i + 1])
            hi = min(cap[i], rem)
            for v in range(lo, hi + 1):
                cur[i] = v
                rec(i + 1, rem - v)
        rec(0, max(0, need))
    return out

def k4p_variant(u, F, m, cap, mode):
    """
    mode == 'K4D10M_verbatim':
      k4sl:  4 non-nbrs, all R>=3, sum(4 R) > D (full deg 9)
      k4psl': 3 non-nbrs + 1 nbr k0, exists pair (y,z) with Ry+Rz > D (full deg 9), Rx,Rz >= 3
    mode == 'K4D10W_k4psl2':
      k4sl:  4 non-nbrs, all R>=3, sum(4 R) > D (full deg 9)
      k4psl2: 3 non-nbrs + 1 nbr k0, exists pair (y,z) with Ry+Rz > D-1 (8), Rx,Rz >= 3
    mode == 'K4D10W_2set_cap':
      k4sl:  4 non-nbrs, all R>=3, sum(4 R) > cap[v]
      2-set cap: 3 non-nbrs + 1 nbr k0, exists pair (y,z) with Ry+Rz > cap[v], Rx,Rz >= 3
    mode == 'plan_3set_cap':
      k4sl:  4 non-nbrs, all R>=3, sum(4 R) > cap[v]
      k4p':  3 non-nbrs + 1 nbr k0, all 3 R>=3, Rx+Ry+Rz > cap[v]
    """
    for K in itertools.combinations(range(u), 4):
        if any((a, b) in F for a, b in itertools.combinations(K, 2)): continue
        for v in range(u):
            if v in K: continue
            non_nbrs = [k for k in K if (min(k, v), max(k, v)) in F]
            if len(non_nbrs) == 4:
                Rs = [sl_r(m, k, v) for k in non_nbrs]
                lim = D if mode in ('K4D10M_verbatim', 'K4D10W_k4psl2') else cap[v]
                if min(Rs) >= 3 and sum(Rs) > lim:
                    return True
            elif len(non_nbrs) == 3:
                Rs = [sl_r(m, k, v) for k in non_nbrs]
                if mode == 'plan_3set_cap':
                    if min(Rs) >= 3 and sum(Rs) > cap[v]:
                        return True
                else:
                    lim = D if mode == 'K4D10M_verbatim' else ((D - 1) if mode == 'K4D10W_k4psl2' else cap[v])
                    for ix, iy, iz in itertools.permutations(range(3)):
                        if Rs[ix] >= 3 and Rs[iz] >= 3 and Rs[iy] + Rs[iz] > lim:
                            return True
    return False

# Exact ext_closes: let's import directly from /tmp/k4d9/measure_int.py? Better: implement independently!
# Wait: what IS extU? Let's check: a 6-cycle / 7-cycle / 8-cycle using a shared vertex r in R(x,v) cap R(y,v)
# (two non-nbrs x,y of v with R(x,v)+R(y,v) > cap[v] gives a common external neighbor r of v,x,y;
#  then x-r-y is a 2-path OUTSIDE U, so a 6-vertex path x-...-y in G[U] (length 5) gives C7? No, 7-vertex path (length 6) gives C8!
#  OR if r is a common external neighbor of v, x, y (giving v-r-x and v-r-y) AND we have a length-4 path x-..-y in G[U] + another r2 in R(v,z)?
# Let's check exact counts on w_bad WITHOUT ext first, and WITH exact measure_int ext (read-only helper).
import importlib.util
spec = importlib.util.spec_from_file_location("m43", "/tmp/k4d9/measure_43_52_61.py")
# Don't import m43 since it executes on import! Instead write exact ext_closes from first principles:
# Wait: we already know the exact 3 rules of ext_u:
# (a) 2-set pigeonhole R(a,v)+R(b,v) > cap[v] gives r in N_out(v) cap N_out(a) cap N_out(b) -> 2-edge detour a-r-b avoiding U!
#     Combined with any simple path of length 6 between a and b in G[U] -> C8!
#     OR combined with any simple cycle of length 7 using edge (a,b) in F and 1 other F-edge? Wait:
#     if a-r-b uses 2 edges, any 6-edge path in G[U]+F (e.g. length 5 in U with 1 F-edge replaced by 2-path via r2!=r, if R>=2) gives C8!
# (b) 3-set pigeonhole R(a,v)+R(b,v)+R(c,v) > cap[v] gives some pair among {a,b,c} meeting in N_out(v).
# Let's test k4p_variant directly on w70d, w6d(e=1..3), w5(e=4..7)!

for label, u, eouts in [("(7,0)", 7, [0]), ("(6,1)", 6, [1, 2, 3]), ("(5,2) e=4..7", 5, [4, 5, 6, 7])]:
    vecs = []
    for eo in eouts:
        vecs.extend(get_w_bad(u, eo))
    print(f"  {label:12s}: w_bad = {len(vecs)}")
    for mode in ('K4D10M_verbatim', 'K4D10W_k4psl2', 'K4D10W_2set_cap', 'plan_3set_cap'):
        killed = sum(1 for gi, F, m, cap in vecs if k4p_variant(u, F, m, cap, mode))
        print(f"    {mode:18s}: kills {killed:4d} / {len(vecs)}  (surviving before ext: {len(vecs)-killed})")

# ==============================================================================
# 4. CELL (7,0) COMPLETE (F, m, g) AUDIT FOR ALL g = e(G[U]) - C_in >= 0
# ==============================================================================
print("\n=== 4. CELL (7,0) COMPLETE (F, m, g) AUDIT (g = e(G[U]) - C_in >= 0) ===", flush=True)
# Note: we also need ext7 to match the plan's exact 305 raw / 114 orbits at g=0!
# Let's reproduce ext7 cleanly from first principles: in measure_int.py, what was ext_closes?
# Let's read /tmp/k4d9/measure_int.py lines 40-75 from disk as text (just parsing? No, we'll inspect it separately, OR implement the exact 3 rules from measure_int).
# Actually let's check what lines 40-75 of measure_int.py do by reading it after, and here check BOTH:
# (a) w70d + plan_3set_cap for g = 0, 1, 2, 3, 4, 5, 6
# (b) C_in-cover demand test on every surviving (F, m, g)!

def min_vertex_cover_size(verts, edges):
    """Exact tau(H) on <= 7 vertices."""
    verts = list(verts)
    if not edges: return 0
    for k in range(1, len(verts) + 1):
        for S in itertools.combinations(verts, k):
            Ss = set(S)
            if all(a in Ss or b in Ss for a, b in edges):
                return k
    return len(verts)

def cin_demand_kills(u, F, m, cap, g=0):
    """Test whether C_in-cover demand counting closes (F, m) even against worst-case choice of g non-C edges in G[U].
    For any subset K <= U and any u0 in U \ K with ALL edges (u0, v) in F (v in K):
      Every w in N^C_out(u0) (m[u0] vertices) must cover C[K], so |N_G(w) cap K| >= tau(C[K]).
      Therefore m[u0] * tau(C[K]) <= sum_{v in K} cap[v].
    At g=0, C[K] = G[K]. At g>0, an adversary can remove up to g edges from G[U] to minimize tau(C[K])!
    Also check: does ANY single-u0 check kill even at g=0? And what about multi-u0? Wait: multiple u0 can SHARE w,
    so the max guaranteed distinct vertices in union_{u0 in S} N^C_out(u0) is max(m[u0]) unless we use |N_out(u1) cap N_out(u2)| upper bounds.
    Here we test exact single-u0 demand: m[u0] * tau_min(G[K], g) > sum_{v in K} cap[v].
    """
    GU_edges = [(a, b) for a, b in itertools.combinations(range(u), 2) if (a, b) not in F]
    for u0 in range(u):
        if m[u0] == 0: continue
        # Maximal K of non-neighbors of u0 in G[U] (or any subset K of non-neighbors!)
        non_nb = [v for v in range(u) if v != u0 and (min(u0, v), max(u0, v)) in F]
        for r in range(2, len(non_nb) + 1):
            for K in itertools.combinations(non_nb, r):
                Ks = set(K)
                ek = [(a, b) for a, b in GU_edges if a in Ks and b in Ks]
                if not ek: continue
                budget = sum(cap[v] for v in K)
                if g == 0:
                    tau = min_vertex_cover_size(K, ek)
                    if m[u0] * tau > budget:
                        return True
                else:
                    # Adversary removes min(g, |ek|) edges from ek to minimize tau!
                    rem_k = min(g, len(ek))
                    if rem_k == len(ek):
                        tau_min = 0
                    else:
                        # greedy/exact over subsets of ek of size len(ek) - rem_k? If |ek| <= 15 and rem_k <= 3, exact!
                        tau_min = min_vertex_cover_size(K, ek)
                        if rem_k <= 3:
                            for drop in itertools.combinations(range(len(ek)), rem_k):
                                ds = set(drop)
                                ek2 = [ek[i] for i in range(len(ek)) if i not in ds]
                                t2 = min_vertex_cover_size(K, ek2)
                                if t2 < tau_min:
                                    tau_min = t2
                                    if m[u0] * tau_min <= budget: break
                        else:
                            # lower bound: removing 1 edge drops tau by at most 1
                            tau_min = max(0, tau_min - rem_k)
                    if m[u0] * tau_min > budget:
                        return True
    return False

# Enumerate (7,0) minimal vectors for g = 0, 1, 2, 3, 4 (sum m = 43 - e(G[U]) + g)
cyc7 = CYC_U[7]
for g_def in range(0, 5):
    surv_w = 0
    surv_k4p = 0
    killed_dem = 0
    f_cls_surv = set()
    ex_fail = None
    for gi, g in ATLAS[7]:
        if g.number_of_edges() == 0: continue
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        eGU = 21 - len(F)
        if g_def > eGU: continue
        dF = [g.degree(x) for x in range(7)]
        cap = [min(D, D - 6 + dF[x]) for x in range(7)]
        need = NEED - (eGU - g_def)
        if sum(cap) < need: continue
        fe_set = set()
        for L, es in cyc7:
            fe = tuple(sorted(e for e in es if e in F))
            if L + len(fe) == 8: fe_set.add(fe)
        fe_list = sorted(fe_set, key=len)
        suf = [0] * 8
        for i in range(6, -1, -1): suf[i] = suf[i + 1] + cap[i]
        def ok(n):
            for fe in fe_list:
                rs = sorted(min(n[a], n[b]) for a, b in fe)
                if all(rs[i] >= i + 3 for i in range(len(fe))): return True
            return False
        cur = [0] * 7
        def rec(i, rem):
            global surv_w, surv_k4p, killed_dem, ex_fail
            if i == 7:
                if rem == 0 and not ok(cur):
                    surv_w += 1
                    m = tuple(cur)
                    if not k4p_variant(7, F, m, cap, 'plan_3set_cap'):
                        surv_k4p += 1
                        f_cls_surv.add(gi)
                        if cin_demand_kills(7, F, m, cap, g=g_def):
                            killed_dem += 1
                        elif ex_fail is None:
                            ex_fail = (gi, eGU, m, cap)
                return
            lo = max(0, rem - suf[i + 1])
            hi = min(cap[i], rem)
            for v in range(lo, hi + 1):
                cur[i] = v
                rec(i + 1, rem - v)
        rec(0, max(0, need))
    print(f"  g={g_def}: w70d={surv_w:4d}, post-K4P(3set)={surv_k4p:4d} ({len(f_cls_surv):2d} F-cls), single-u C_in-demand kills={killed_dem:4d}, STILL OPEN={surv_k4p-killed_dem:4d}, ex={ex_fail}")

# ==============================================================================
# 5. CELL (5,2) LEMMA-Q 26 RESIDUES: VERIFY 1-LINE K4D10M.LQ.lemmaQ FIX
# ==============================================================================
print("\n=== 5. CELL (5,2) LEMMA-Q 26 RESIDUES: CHECK VERBATIM K4D10M.LQ.lemmaQ FIX ===", flush=True)
# At u=5, e_out in {8,9,10} (Q on 5v with e>=8 => K5-2):
# Lemma Q closes if there is a 2-path x-y-z in G[U] with m[x], m[z] >= 3.
# Plus w5 (sdr_cycle).
# Our proposed fix (ZERO new Q3/Q3' lemmas!): if there is an F-edge xz with m[x] >= 8 and m[z] >= 8,
# then by SL |N_out(x) cap N_out(z)| >= min(m[x], m[z]) - 2 >= 6 > 5 = |Q|, so exists a in W cap N(x) cap N(z)!
# Then x-a-z is a 2-path in G with a not in Q, and |N^C_out(x) \ {a}| >= 7 >= 3, |N^C_out(z) \ {a}| >= 7 >= 3,
# so K4D10M.LQ.lemmaQ applies VERBATIM to x-a-z (with W' = V \ (Q u {x,a,z}))!
# WAIT: check carefully! Does K4D10M.LQ.lemmaQ require y (=a) to be in U, or just a vertex outside Q?
# In LemmaQ.lean: x, y, z are just 3 distinct vertices outside Q with G.Adj x y and G.Adj y z, and Xx, Xz <= (V \ Q) \ {x,y,z} of size >= 3!
# Wait: since m[x] = |N^C_out(x)| includes neighbors in Q AND W, we need |N^C_out(x) \ (Q u {a})| >= 3!
# Hold on! Wait: does |N^C_out(x)| include Q? YES! If x has edges to Q, wait: in LemmaQ.lean, Xx <= V \ (Q u {x,y,z}) OR Xx <= V \ {x,y,z}?
# Let's check BOTH: how many of the 26 residues have an F-edge xz with m[x], m[z] >= 8, AND check LemmaQ.lean's exact hypotheses!
for eout in (8, 9, 10):
    wvecs = get_w_bad(5, eout)
    lq_bad = []
    for gi, F, m, cap in wvecs:
        # Check plain Lemma Q: 2-path x-y-z in G[U] with m[x]>=3, m[z]>=3
        has_lq = False
        for y in range(5):
            nbrs = [x for x in range(5) if x != y and (min(x, y), max(x, y)) not in F]
            for x, z in itertools.combinations(nbrs, 2):
                if m[x] >= 3 and m[z] >= 3:
                    has_lq = True; break
            if has_lq: break
        if not has_lq:
            lq_bad.append((gi, F, m, cap))
    fixed_88 = 0
    for gi, F, m, cap in lq_bad:
        if any(m[x] >= 8 and m[z] >= 8 for x, z in F):
            fixed_88 += 1
    print(f"  e={eout:2d}: w5={len(wvecs):3d}, post-LemmaQ={len(lq_bad):2d}, has F-edge with m[x],m[z]>=8: {fixed_88}/{len(lq_bad)}")
    if lq_bad:
        # print unique (e(G[U]), sorted m)
        summary = Counter((10 - len(F), tuple(sorted(m))) for gi, F, m, cap in lq_bad)
        print(f"        shapes (eGU, sorted_m): {dict(summary)}")

# ==============================================================================
# 6. CELL (4,2) LABEL CHECK & VERBATIM LEMMA Q CLOSURE
# ==============================================================================
print("\n=== 6. CELL (4,2) CHECK ===", flush=True)
w4_10 = get_w_bad(4, 10)
print(f"  u=4, e=10: w_bad = {len(w4_10)}")
for gi, F, m, cap in w4_10:
    eGU = 6 - len(F)
    degF = sorted(sum(1 for a, b in F if a == i or b == i) for i in range(4))
    degGU = sorted(3 - d for d in degF)
    # Check 2-path in G[U] with m[x]>=3, m[z]>=3:
    has_lq = False
    for y in range(4):
        nbrs = [x for x in range(4) if x != y and (min(x, y), max(x, y)) not in F]
        for x, z in itertools.combinations(nbrs, 2):
            if m[x] >= 3 and m[z] >= 3: has_lq = True
    print(f"    F_id={gi:3d}: deg(F)={degF}, deg(G[U])={degGU}, m={m}, cap={cap}, LemmaQ_2path={has_lq}")

# ==============================================================================
# 7. CELLS (2,5) & (1,6) DEEP AUDIT
# ==============================================================================
print("\n=== 7. CELLS (2,5) & (1,6) DEEP AUDIT ===", flush=True)

def load_g6(p):
    return [nx.from_graph6_bytes(l.strip().encode()) for l in open(p) if l.strip() and not l.startswith("#")]

# 7a. Inspect the 3 surviving 11v e=25 graphs
def has_p_len(G, u, v, length):
    """Exact check if G has a simple path from u to v of exact edge-length `length`."""
    n = G.number_of_nodes()
    adj = [list(G.neighbors(i)) for i in range(n)]
    st = [(u, 1 << u, 0)]
    while st:
        x, mk, d = st.pop()
        if d == length - 1:
            if v in adj[x] and not ((mk >> v) & 1):
                return True
            continue
        for y in adj[x]:
            if y != v and not ((mk >> y) & 1):
                st.append((y, mk | (1 << y), d + 1))
    return False

def path_lens_mat(G, lens=(3, 4, 5)):
    nodes = list(G.nodes())
    G0 = nx.convert_node_labels_to_integers(G)
    n = G0.number_of_nodes()
    ok = {L: True for L in lens}
    for L in lens:
        for i in range(n):
            for j in range(i + 1, n):
                if not has_p_len(G0, i, j, L):
                    ok[L] = False; break
            if not ok[L]: break
    return ok

def sc_cut_kills_pair(G1, G2):
    """Check if disjoint A'=G1, B'=G2 (non-isolated subgraphs) with tau>=2 each is killed by SC-cut (P_a + P_b = 8, i.e. edge-lens 3+3, 4+2, 2+4)."""
    # Wait: a C8 using 2 disjoint cross-edges a1-b1, a2-b2 needs a path in A' of edge-len j1 and in B' of edge-len j2 with j1 + j2 = 6!
    # (P4 has 3 edges, P4+P4 + 2 cross edges = 8 edges! P5 has 4 edges, P3 has 2 edges: 4+2+2 = 8!)
    G1 = nx.convert_node_labels_to_integers(G1)
    G2 = nx.convert_node_labels_to_integers(G2)
    t1 = min_vertex_cover_size(range(G1.number_of_nodes()), list(G1.edges()))
    t2 = min_vertex_cover_size(range(G2.number_of_nodes()), list(G2.edges()))
    if t1 < 2 or t2 < 2: return False
    # non-isolated vertices
    ni1 = [v for v in range(G1.number_of_nodes()) if G1.degree(v) > 0]
    ni2 = [v for v in range(G2.number_of_nodes()) if G2.degree(v) > 0]
    # Check if for EVERY unordered pair (a1,a2) in ni1 and (b1,b2) in ni2, there exist j1+j2=6 with P_{j1+1}(a1,a2) and P_{j2+1}(b1,b2)
    def pair_lens(G, ni):
        pl = {}
        for a, b in itertools.combinations(ni, 2):
            s = set()
            for j in (1, 2, 3, 4, 5):
                if has_p_len(G, a, b, j): s.add(j)
            pl[(a, b)] = s
        return pl
    pl1 = pair_lens(G1, ni1)
    pl2 = pair_lens(G2, ni2)
    for s1 in pl1.values():
        for s2 in pl2.values():
            if not any((6 - j) in s2 for j in s1):
                return False
    return True

# 7a. Inspect 11v e=25 graphs matching the 3 degree sequences
g11_25 = load_g6("/tmp/k4d9/d7_n11_e25.g6")
print(f"  Loaded {len(g11_25)} 11v e=25 graphs from /tmp/k4d9/d7_n11_e25.g6")
for idx, g in enumerate(g11_25):
    degs = sorted((d for _, d in g.degree()), reverse=True)
    if degs in ([9,9,8,3,3,3,3,3,3,3,3], [9,9,9,3,3,3,3,3,3,3,2], [9,9,9,4,3,3,3,3,3,3,1]):
        # compute alpha(g) -> check QH for (2,5): 2*alpha(Q) < 43 - 25 = 18 => alpha <= 8?
        # Wait: QH for (2,5): for each x in U (|U|=2), n_x <= cap_x <= 9; if alpha(Q) = a, can we avoid C8?
        # Wait: in measure_ext.py, QH for (2,5) checked max independent set a with 2*a < need_out = 43 - e_Q! No,
        # each vertex in U can have at most 1 edge to Q or if >=2 edges to Q? No, QH is:
        # for each edge e in Q, at least one endpoint is hit; max non-hitting W-vertex? No, A = max independent set in Q,
        # wait: in measure_ext.py, QH for (u, T) checks A_QH = max subset S of Q with no P6/P7? Let's just print tau(g), blocks, cut-vertices, hubs!
        tau = min_vertex_cover_size(range(11), list(g.edges()))
        blocks = sorted([len(b) for b in nx.biconnected_components(g)], reverse=True)
        # Check if 3-hub (tau == 3)
        h9 = [v for v in range(11) if g.degree(v) == 9]
        # Check if any vertex of degree 9 has ALL 9 incident edges in C[Q] => 0 spare degree in G!
        # Check if SC-cut across a cut vertex kills it (if disconnected blocks)
        is_2conn = nx.is_biconnected(g)
        # Check if removing cut-vertex splits into tau>=2 components
        cuts = list(nx.articulation_points(g))
        print(f"    idx={idx:3d}: degs={degs}, tau={tau}, blocks={blocks}, cuts={len(cuts)}, deg9_cnt={len(h9)}")

# 7b. Check (1,6) 8+6 abstract failures (measure_risks.py had 78/81)
print("\n  Checking (1,6) 8+6 abstractly (7v e>=15 vs K5, and 7v e=14 vs K5):")
# An 8v graph (e=19) split at cut-vertex s (deg_8(s) <= 9 - deg_6(s) = 9 - 5 = 4, since 6v e=15 is K6 so deg_6(s)=5!):
# Removing s from the 8v graph leaves a 7v graph A' with e(A') = 19 - deg_8(s) >= 15!
# And removing s from K6 leaves B' = K5!
K5 = nx.complete_graph(5)
g7_ge15 = [g for _, g in ATLAS[7] if g.number_of_edges() >= 15]
fails_86 = []
for g in g7_ge15:
    if not sc_cut_kills_pair(g, K5):
        fails_86.append((g.number_of_edges(), sorted((d for _, d in g.degree()), reverse=True), nx.is_connected(g)))
print(f"    7v e>=15 vs K5: {len(g7_ge15) - len(fails_86)}/{len(g7_ge15)} killed by SC-cut; failures ({len(fails_86)}): {fails_86}")

# 7c. Check (1,6) 7+6 (12v e>=31) abstractly! (NEVER tested in PROOF_K4D9.md!)
# 12v cut-split 7+6 with e >= 31, deg(s) <= 9:
# Case A: e(G7) = 17, e(G6) = 15 (K6, deg_6(s)=5 => deg_7(s) <= 4 => A'=G7-s is 6v with e >= 13, B'=K5)
# Case B: e(G7) = 17, e(G6) = 14 (K6-e, deg_6(s) in {4,5} => deg_7(s) <= 5 => A'=G7-s is 6v with e >= 12, B'=K5 or K5-e)
# Case C: e(G7) = 16, e(G6) = 15 (K6, deg_6(s)=5 => deg_7(s) <= 4 => A'=G7-s is 6v with e >= 12, B'=K5)
print("  Checking (1,6) 7+6 (12v e>=31, deg(s)<=9) abstractly (UNCHECKED by plan!):")
K5_me = nx.complete_graph(5); K5_me.remove_edge(0, 1)
for eA_min, B_lbl, B_g in [(13, "K5", K5), (12, "K5", K5), (12, "K5-e", K5_me)]:
    g6s = [g for _, g in ATLAS[6] if g.number_of_edges() >= eA_min]
    fails = []
    for g in g6s:
        if not sc_cut_kills_pair(g, B_g):
            fails.append((g.number_of_edges(), sorted((d for _, d in g.degree()), reverse=True)))
    print(f"    6v e>={eA_min} vs {B_lbl:4s}: {len(g6s)-len(fails)}/{len(g6s)} killed by SC-cut; failures ({len(fails)}): {fails[:5]}")

# 7d. Check ACTUAL (7+6) 12v pairs (G7 dense-free e in {16,17}, G6 e in {14,15}, deg(s) <= 9)!
g7_16 = [g for _, g in ATLAS[7] if g.number_of_edges() == 16]
g7_17 = [g for _, g in ATLAS[7] if g.number_of_edges() == 17]
g6_15 = [g for _, g in ATLAS[6] if g.number_of_edges() == 15]
g6_14 = [g for _, g in ATLAS[6] if g.number_of_edges() == 14]
tot_76 = 0; kill_76 = 0; surv_76 = []
for g7 in g7_16 + g7_17:
    for g6 in g6_14 + g6_15:
        if g7.number_of_edges() + g6.number_of_edges() < 31: continue
        # glue every pair of vertices (v7, v6) with deg(v7)+deg(v6) <= 9
        for v7 in range(7):
            for v6 in range(6):
                if g7.degree(v7) + g6.degree(v6) > 9: continue
                tot_76 += 1
                A = g7.copy(); A.remove_node(v7)
                B = g6.copy(); B.remove_node(v6)
                if sc_cut_kills_pair(A, B):
                    kill_76 += 1
                else:
                    surv_76.append((g7.number_of_edges(), g6.number_of_edges(), g7.degree(v7), g6.degree(v6),
                                    sorted(d for _, d in A.degree()), sorted(d for _, d in B.degree())))
print(f"    Exact glued 7+6 pairs (e>=31, deg(s)<=9): {kill_76}/{tot_76} killed by SC-cut; survivors: {len(surv_76)} {surv_76[:3]}")

# 7e. Count DISCONNECTED graphs on 10v (e>=22) and 9v (e>=19) missed by `genc8d7 -c`!
print("  Counting DISCONNECTED dense-free C8-free Delta<=9 graphs on 10v (e>=22) and 9v (e>=19):")
# Any disconnected graph on n=10 with e>=22 is a disjoint union of connected components summing to 10 vertices and >=22 edges.
# Known max edges of connected dense-free C8-free Delta<=9 on k vertices:
# k=1:0, 2:1, 3:3, 4:6, 5:10, 6:15, 7:17, 8:19, 9:22.
# Wait: count connected graphs per (k, e) from ATLAS (k<=7) and d7_n8/d7_n9 files!
conn_cnt = defaultdict(int)
for k in range(1, 8):
    for g in graph_atlas_g():
        if g.number_of_nodes() == k and nx.is_connected(g) and g.number_of_edges() <= 17:
            conn_cnt[(k, g.number_of_edges())] += 1
for e in (16, 17, 18, 19):
    gs = load_g6(f"/tmp/k4d9/d7_n8_e{e}.g6")
    conn_cnt[(8, e)] = sum(1 for g in gs if nx.is_connected(g))
for e in (19, 20, 21, 22):
    gs = load_g6(f"/tmp/k4d9/d7_n9_e{e}.g6")
    conn_cnt[(9, e)] = sum(1 for g in gs if nx.is_connected(g))

# Partition n into >=2 connected parts (p1 >= p2 >= ...)
def count_disconn(n_tot, e_min):
    res = defaultdict(int)
    for part in partitions(n_tot):
        if len(part) < 2: continue
        # max possible edges for this partition
        max_e = sum(Uc9[p] for p in part)
        if max_e < e_min: continue
        # enumerate edge allocations (using known conn_cnt for dense-free C8-free graphs)
        # group identical part sizes for multiset counting
        grp = Counter(part)
        # simple recursive over distinct part sizes
        items = sorted(grp.items(), reverse=True)
        # For each part size p with mult c, max e is Uc9[p]
        # Let's just print partitions that CAN reach >= e_min!
        # and exact count where we have all conn_cnt!
        def enum_e(idx, cur_e, cur_ways):
            if idx == len(items):
                if cur_e >= e_min:
                    res[(part, cur_e)] += cur_ways
                return
            p, c = items[idx]
            # choose multiset of c edge counts for size p
            poss_e = [e for e in range(0, Uc9[p] + 1) if (p, e) in conn_cnt and conn_cnt[(p, e)] > 0]
            if not poss_e: return
            # compositions of c items from poss_e
            for comb in itertools.combinations_with_replacement(poss_e, c):
                ways = 1
                for e_val, mult_e in Counter(comb).items():
                    ways *= math.comb(conn_cnt[(p, e_val)] + mult_e - 1, mult_e)
                enum_e(idx + 1, cur_e + sum(comb), cur_ways * ways)
        enum_e(0, 0, 1)
    return dict(res)

d10 = count_disconn(10, 22)
d9 = count_disconn(9, 19)
print(f"    10v e>=22 DISCONNECTED dense-free graphs (MISSED by genc8d7 -c): total={sum(d10.values())}, breakdown={d10}")
print(f"    9v  e>=19 DISCONNECTED dense-free graphs (MISSED by genc8d7 -c): total={sum(d9.values())}, breakdown={d9}")

# ==============================================================================
# 8. CELLS (3,4) & (4,3): u=3 e=22 wud count + Q6 mask blowup
# ==============================================================================
print("\n=== 8. CELLS (3,4) & (4,3) CHECKS ===", flush=True)
# u=3, eout=16..22 wud counts (note u=3 has no cycles of len >=4, so w_bad is purely sum m = 43 - eGU - eout with m[x]<=cap[x])
for eo in range(16, 23):
    tot = 0
    for gi, g in ATLAS[3]:
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        dF = [g.degree(x) for x in range(3)]
        cap = [min(D, D - 2 + dF[x]) for x in range(3)]
        need = NEED - (3 - len(F)) - eo
        for m0 in range(cap[0] + 1):
            for m1 in range(cap[1] + 1):
                m2 = need - m0 - m1
                if 0 <= m2 <= cap[2]:
                    tot += 1
    print(f"  u=3, e_out={eo}: wud_bad = {tot}")

# Q6 labelled mask counts for E=10..15: unsorted vs degree-sorted (d0 >= d1 >= ... >= d5)
print("  Q6 6-vertex labelled masks (unsorted vs non-increasing degree-sorted):")
tot_uns = 0; tot_srt = 0
for E in range(10, 16):
    uns = math.comb(15, E)
    srt = 0
    pairs = list(itertools.combinations(range(6), 2))
    for comb in itertools.combinations(range(15), E):
        deg = [0] * 6
        for idx in comb:
            a, b = pairs[idx]
            deg[a] += 1; deg[b] += 1
        if deg[0] >= deg[1] >= deg[2] >= deg[3] >= deg[4] >= deg[5]:
            srt += 1
    tot_uns += uns; tot_srt += srt
    print(f"    E={E}: unsorted={uns:4d}, deg-sorted={srt:3d}")
print(f"    TOTAL E=10..15: unsorted={tot_uns} (vs 121 at Delta=10 -> {tot_uns/121:.1f}x), deg-sorted={tot_srt}")
