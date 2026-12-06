# Neon critique of a plan, not a proof; native review pending
"""Targeted Section (2) precision follow-up:
  1. Exact post-(extU + K4P) delta between K4D10M verbatim vs plan's 3-set cap[v] on (7,0), (6,1), (5,2) e=4..7.
  2. Exact (7,0) post-(w70d + ext7 + K4P_3set) raw & Aut(F)-orbit counts for ALL g = e(G[U]) - C_in in 0..4,
     plus test of (a) single-u C_in-cover demand and (b) C_in-cover + 5-vertex path in G[K] on both g=0 and g>0.
  3. Pinpoint exact 3 surviving (2,5) 11v e=25 graphs (tau, hubs, exact 1-line degree-9 saturation check for #3).
"""

import itertools
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

D = 9
NEED = 43

ATLAS = {u: [] for u in range(4, 8)}
for gi, g in enumerate(graph_atlas_g()):
    n = g.number_of_nodes()
    if n in ATLAS:
        ATLAS[n].append((gi, g))

def get_cycles_u(u):
    out = []
    for L in range(3, min(u, 8) + 1):
        for comb in itertools.combinations(range(u), L):
            v0 = comb[0]
            for perm in itertools.permutations(comb[1:]):
                if perm[0] < perm[-1]:
                    cyc = (v0,) + perm
                    edges = tuple((min(cyc[i], cyc[(i+1)%L]), max(cyc[i], cyc[(i+1)%L])) for i in range(L))
                    out.append((L, edges))
    return out

CYC_U = {u: get_cycles_u(u) for u in (5, 6, 7)}

def sl_r(m, x, y):
    return max(0, min(m[x], m[y]) - 2)

def extU_closes(u, F, m, cap):
    c = {e: sl_r(m, e[0], e[1]) for e in F}
    r = {}
    for x, y in itertools.combinations(range(u), 2):
        best = c.get((x, y), 0)
        for v in range(u):
            if v == x or v == y: continue
            k1 = (x, v) if x < v else (v, x)
            k2 = (y, v) if y < v else (v, y)
            if k1 in c and k2 in c:
                val = c[k1] + c[k2] - cap[v]
                if val > best: best = val
        r[(x, y)] = best
    for L, es in CYC_U[u]:
        need_conn = 8 - L
        if need_conn < 0 or need_conn > L: continue
        fe = [e for e in es if e in F]
        ge = [e for e in es if e not in F]
        extra = need_conn - len(fe)
        if extra < 0 or extra > len(ge): continue
        if extra == 0:
            rs = sorted(r[e] for e in fe)
        else:
            ge_r = sorted((r[e] for e in ge), reverse=True)[:extra]
            rs = sorted([r[e] for e in fe] + ge_r)
        if all(rs[i] >= i + 1 for i in range(need_conn)):
            return True
    return False

def k4p_variant(u, F, m, cap, mode):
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
                    lim = D if mode == 'K4D10M_verbatim' else (D - 1)
                    for ix, iy, iz in itertools.permutations(range(3)):
                        if Rs[ix] >= 3 and Rs[iz] >= 3 and Rs[iy] + Rs[iz] > lim:
                            return True
    return False

def get_w_ext_bad(u, eout, g_def=0):
    cyc_u = CYC_U[u]
    out = []
    for gi, g in ATLAS[u]:
        if u == 7 and eout == 0 and g.number_of_edges() == 0: continue
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        eGU = u * (u - 1) // 2 - len(F)
        if g_def > eGU: continue
        dF = [g.degree(x) for x in range(u)]
        cap = [min(D, D - (u - 1) + dF[x]) for x in range(u)]
        need = NEED - (eGU - g_def) - eout
        if sum(cap) < need: continue
        fe_set = set()
        for L, es in cyc_u:
            if L < 4: continue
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
                    m = tuple(cur)
                    if not extU_closes(u, F, m, cap):
                        out.append((gi, g, F, m, tuple(cap)))
                return
            lo = max(0, rem - suf[i + 1])
            hi = min(cap[i], rem)
            for v in range(lo, hi + 1):
                cur[i] = v
                rec(i + 1, rem - v)
        rec(0, max(0, need))
    return out

def count_orbits(vecs):
    aut_cache = {}
    orbs = set()
    for gi, g, F, m, cap in vecs:
        if gi not in aut_cache:
            aut_cache[gi] = list(nx.algorithms.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
        auts = aut_cache[gi]
        canon = min(tuple(m[p[i]] for i in range(len(m))) for p in auts)
        orbs.add((gi, canon))
    return orbs

print("=== 1. EXACT POST-(w + extU) DELTA: K4D10M verbatim vs plan_3set_cap ===", flush=True)
for label, u, eouts in [("(7,0)", 7, [0]), ("(6,1)", 6, [1, 2, 3]), ("(5,2) e=4..7", 5, [4, 5, 6, 7])]:
    vecs = []
    for eo in eouts:
        vecs.extend(get_w_ext_bad(u, eo))
    s_verb = [x for x in vecs if not k4p_variant(u, x[2], x[3], x[4], 'K4D10M_verbatim')]
    s_plan = [x for x in vecs if not k4p_variant(u, x[2], x[3], x[4], 'plan_3set_cap')]
    print(f"  {label:12s}: post-(w+ext)={len(vecs):3d} -> K4D10M_verbatim leaves {len(s_verb):3d} ({len(count_orbits(s_verb)):3d} orbs) vs plan_3set_cap leaves {len(s_plan):3d} ({len(count_orbits(s_plan)):3d} orbs)  [delta={len(s_verb)-len(s_plan)} raw]")

print("\n=== 2. EXACT (7,0) POST-(w70d + ext7 + K4P_3set) FOR g = 0..4 ===", flush=True)
def min_vc(verts, edges):
    if not edges: return 0
    for k in range(1, len(verts) + 1):
        for S in itertools.combinations(verts, k):
            Ss = set(S)
            if all(a in Ss or b in Ss for a, b in edges): return k
    return len(verts)

def has_p5_all_pairs(verts, edges):
    """True iff every distinct pair in verts has a 5-vertex path (len 4) in (verts, edges)."""
    if len(verts) < 5: return False
    adj = {v: set() for v in verts}
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    for a, b in itertools.combinations(verts, 2):
        # check path of length 4 from a to b
        found = False
        st = [(a, {a}, 0)]
        while st:
            x, vis, d = st.pop()
            if d == 3:
                if b in adj[x]: found = True; break
                continue
            for y in adj[x]:
                if y != b and y not in vis:
                    st.append((y, vis | {y}, d + 1))
        if not found: return False
    return True

def cin_heuristics(F, m, cap, g_def):
    """Check (a) single-u C_in demand (worst-case g_def edges dropped from C[K]),
    (b) C_in-cover + 5-vertex path in G[K] (needs u0 with m[u0]>=2, K non-nbrs of u0, G[K] has P5 between all pairs, and |E(G[K])| > g_def so C[K] has >=1 edge => each w hits >=1 vertex of K; if tau(C[K])>=2 then ANY 2 distinct w1,w2 hit 2 distinct vertices of K => u0-w1-P5-w2-u0 = C8!)."""
    GU_edges = [(a, b) for a, b in itertools.combinations(range(7), 2) if (a, b) not in F]
    dem_ok = False
    p5_ok = False
    for u0 in range(7):
        if m[u0] == 0: continue
        non_nb = [v for v in range(7) if v != u0 and (min(u0, v), max(u0, v)) in F]
        for r in range(2, len(non_nb) + 1):
            for K in itertools.combinations(non_nb, r):
                Ks = set(K)
                ek = [(a, b) for a, b in GU_edges if a in Ks and b in Ks]
                if not ek: continue
                budget = sum(cap[v] for v in K)
                # compute worst-case tau after dropping min(g_def, len(ek)) edges
                if g_def == 0:
                    tau_min = min_vc(K, ek)
                elif g_def >= len(ek):
                    tau_min = 0
                elif g_def <= 3:
                    tau_min = min_vc(K, ek)
                    for drop in itertools.combinations(range(len(ek)), g_def):
                        ds = set(drop)
                        t2 = min_vc(K, [ek[i] for i in range(len(ek)) if i not in ds])
                        if t2 < tau_min:
                            tau_min = t2
                            if tau_min == 0: break
                else:
                    tau_min = max(0, min_vc(K, ek) - g_def)
                if m[u0] * tau_min > budget:
                    dem_ok = True
                if m[u0] >= 2 and tau_min >= 2 and has_p5_all_pairs(K, ek):
                    p5_ok = True
    return dem_ok, p5_ok

for g_def in range(0, 5):
    we = get_w_ext_bad(7, 0, g_def=g_def)
    surv = [x for x in we if not k4p_variant(7, x[2], x[3], x[4], 'plan_3set_cap')]
    orbs = count_orbits(surv)
    fcls = {x[0] for x in surv}
    # Test demand + p5 on representatives of each orbit
    seen = set()
    dem_k = 0; p5_k = 0; either_k = 0
    open_examples = []
    for gi, g, F, m, cap in surv:
        auts = list(nx.algorithms.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
        canon = (gi, min(tuple(m[p[i]] for i in range(7)) for p in auts))
        if canon in seen: continue
        seen.add(canon)
        dk, pk = cin_heuristics(F, m, cap, g_def)
        if dk: dem_k += 1
        if pk: p5_k += 1
        if dk or pk: either_k += 1
        elif len(open_examples) < 3:
            open_examples.append((gi, 21 - len(F), m, cap))
    print(f"  g={g_def}: post-(w70d+ext7+K4P3) = {len(surv):3d} raw / {len(orbs):3d} orbs ({len(fcls):2d} F-cls) | dem={dem_k:2d}, p5={p5_k:2d}, either={either_k:2d}, STILL_OPEN={len(orbs)-either_k:3d} | ex={open_examples[:2]}")

print("\n=== 3. EXACT 3 SURVIVING (2,5) 11v e=25 GRAPHS ===", flush=True)
def load_g6(p):
    return [nx.from_graph6_bytes(l.strip().encode()) for l in open(p) if l.strip() and not l.startswith("#")]

# Re-run exact SC-cut + QH on the 8 candidate 11v e=25 graphs
def has_p_len(adj, u, v, length):
    st = [(u, 1 << u, 0)]
    while st:
        x, mk, d = st.pop()
        if d == length - 1:
            if v in adj[x] and not ((mk >> v) & 1): return True
            continue
        for y in adj[x]:
            if y != v and not ((mk >> y) & 1):
                st.append((y, mk | (1 << y), d + 1))
    return False

def qh_25_closes(G):
    """Exact QH for (2,5) on 11v e=25: need sum_{x in U} n_x >= 43 - 25 - e(G[U]) = 18 - e_U.
    At e_U = 0: need n0 + n1 >= 18; at e_U = 1: need n0 + n1 >= 17.
    QH gives: if no admissible pair (S,T) => every C-edge from U lies in Q (Wait: actually no W-neighbors!), so n_x <= A_free(Q)!
    Thus if 2 * A_free(Q) < 17 (i.e. A_free <= 8) AND no admissible pair => QH closes!"""
    n = G.number_of_nodes()
    adj = [list(G.neighbors(i)) for i in range(n)]
    # R7: pairs connected by P7 (len 6); R6: pairs connected by P6 (len 5)
    p7 = [0] * n; p6 = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if has_p_len(adj, i, j, 6): p7[i] |= (1 << j); p7[j] |= (1 << i)
            if has_p_len(adj, i, j, 5): p6[i] |= (1 << j); p6[j] |= (1 << i)
    # FreeS: S <= V with no P7 pair inside S -> compute max |S|!
    # Also check if any admissible pair (S, T): S, T non-empty?, no P7 in S, no P7 in T, no P6 between S and T, and S covers all edges?
    # Actually let's check max |S| with no P7 pair inside S AND check if any S (|S|<=9) has every edge of Q meeting S (cover!) and no P6...
    # Better: check exact measure_ext.py QH condition for (2,5):
    # A subset S of Q is valid for W-neighbor of x iff S covers all edges of Q (vertex cover!) AND S has no P6-pair?
    # No: x-w-q1-P6-q2-x is C8 (needs q1,q2 in N(w) and x in N(q1)?? No: w-q1-P5-q2-w is C7!
    # Wait: x-w (in C) vs edge ab in Q: either x hits {a,b} or w hits {a,b}! So S_x u S_w covers E(Q)!
    # Admissible pair (S, T): S (N_Q(x)) has no P7 (x-q1-P7-q2-x = C8), T (N_Q(w)) has no P6 (w-q1-P6-q2-w? Wait: len 5 path has 6 verts, + w = C7! len 6 path has 7 verts, + w = C8!
    # And x-w-q2-P6-q1-x = 1+1+5+1 = 8 -> no P6 between S and T! And S u T covers all edges of Q!).
    vc_all = []
    # Check if exists S, T <= V with S u T a vertex cover of G, no P7 inside S, no P7 inside T, no P6 between S and T (including S cap T? No, q1!=q2).
    # Actually let's print P7/P6 complement clique size and check!
    # Even better: check if exists S (no P7) and T (no P7) with S u T covering all edges and no (s in S, t in T, s != t) in P6!
    edges = list(G.edges())
    free_sets = []
    for mk in range(1 << n):
        ok = True
        for i in range(n):
            if (mk >> i) & 1 and (p7[i] & mk):
                ok = False; break
        if ok: free_sets.append(mk)
    a_max = max(bin(mk).count("1") for mk in free_sets)
    # Check admissible pair (S, T)
    has_adm = False
    for S in free_sets:
        # uncovered edges by S must be covered by T
        unc = [(u, v) for u, v in edges if not (((S >> u) & 1) or ((S >> v) & 1))]
        # T cannot contain any vertex that has a P6 neighbor in S (distinct)
        forb_T = 0
        for i in range(n):
            if (S >> i) & 1:
                forb_T |= p6[i]
        # Can we pick T <= (~forb_T) with no P7 inside T covering unc?
        # Check against free_sets filtered by (T & forb_T) == 0
        for T in free_sets:
            if T & forb_T: continue
            if all(((T >> u) & 1) or ((T >> v) & 1) for u, v in unc):
                has_adm = True; break
        if has_adm: break
    return a_max, has_adm

g11 = load_g6("/tmp/k4d9/d7_n11_e25.g6")
for idx in (0, 1, 3, 7, 9, 11, 14, 16):
    g = g11[idx]
    degs = sorted((d for _, d in g.degree()), reverse=True)
    tau = min_vc(range(11), list(g.edges()))
    blocks = sorted([len(b) for b in nx.biconnected_components(g)], reverse=True)
    a_max, has_adm = qh_25_closes(g)
    # Also check edges inside the 3 top-degree vertices, and whether any edge misses the 3 top-degree vertices!
    top3 = sorted(range(11), key=lambda v: -g.degree(v))[:3]
    top3_s = set(top3)
    miss_top3 = [(u, v) for u, v in g.edges() if u not in top3_s and v not in top3_s]
    print(f"  idx={idx:2d}: degs={degs}, tau={tau}, blocks={blocks}, a_max={a_max}, has_adm={has_adm}, miss_top3={miss_top3}")
