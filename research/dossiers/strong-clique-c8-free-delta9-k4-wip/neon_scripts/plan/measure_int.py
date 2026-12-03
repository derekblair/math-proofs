# Neon brainstorm/plan, not a proof; native review pending
"""Measure interior & mixed cells at Delta=9: (7,0), (6,1), (5,2), (4,2), (4,3), (3,3) survivor, (2,5) survivors, and (1,6)."""

import itertools
import time
import collections
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

D = 9
TGT = 42
NEED = 43

ATLAS = {u: [(gi, g) for gi, g in enumerate(graph_atlas_g()) if g.number_of_nodes() == u] for u in range(3, 8)}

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

# --- Generalized extU: SL + triple pigeonhole + ALL weight-8 cycles (both G-edge weight 1 AND detour/connector weight 2) ---
def bounds_U(u, F, m, cap):
    # c(x,y) = max(0, min(m[x], m[y]) - 2) for (x,y) in F
    c = {}
    for x, y in itertools.combinations(range(u), 2):
        if (x, y) in F:
            c[(x, y)] = max(0, min(m[x], m[y]) - 2)
    # r(x,y) for ANY pair (x,y): max(c(x,y) if in F else 0, max_{v != x,y with xv,yv in F} c(x,v)+c(y,v)-cap[v])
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
    return c, r

def extU_closes(u, F, m, cap):
    # Check ALL cycles of length L in 3..u where each edge e is either:
    # - a G-edge (weight 1, if e not in F), OR
    # - a connector detour (weight 2, using realizer bound r[e])
    # Total weight = L + (#connector steps) == 8, and sorted r's satisfy r[i] >= i+1.
    _, r = bounds_U(u, F, m, cap)
    for L, es in CYC_CACHE[u]:
        need_conn = 8 - L
        if need_conn < 0 or need_conn > L: continue
        # F-edges MUST be connectors; remaining (need_conn - |fe|) connectors can be chosen among G-edges!
        fe = [e for e in es if e in F]
        ge = [e for e in es if e not in F]
        extra = need_conn - len(fe)
        if extra < 0 or extra > len(ge): continue
        if extra == 0:
            rs = sorted(r[e] for e in fe)
            if all(rs[i] >= i + 1 for i in range(need_conn)): return True
        else:
            # Pick top `extra` G-edges by r[e] (optimal!)
            ge_r = sorted((r[e] for e in ge), reverse=True)[:extra]
            rs = sorted([r[e] for e in fe] + ge_r)
            if all(rs[i] >= i + 1 for i in range(need_conn)): return True
    return False

def sl_r(m, cap, x, v):
    # Wait: SL gives |N_out(x) \cap N_out(v)| >= min(m[x], m[v]) - 2.
    # SL+ (when v is at cap or |N^C(v)| - cap[x] >= 3):
    # Wait: if m[v] - cap[x] >= 3, then |N^C(v) \ N(x)| >= m[v] - cap[x] >= 3, so |N^C(x) \ N(v)| <= 2, giving |N(x) \cap N(v)| >= m[x] - 2!
    # That's already min(m[x], m[v]) - 2 since m[x] <= cap[x] < m[v]!
    return max(0, min(m[x], m[v]) - 2)

def k4p_closes(u, F, m, cap):
    # Lemma K4P: K = {k1..k4} a K4 in G[U], v not in K adjacent to NONE of K in G[U],
    # R_k >= 3 for all k in K and sum R_k > cap[v] (since |N_out(v)| <= cap[v]).
    # Also Lemma K4P': K = {k1..k4} a K4 in G[U], v adjacent to EXACTLY ONE vertex k0 of K in G[U],
    # and for the 3 non-neighbors k1, k2, k3: R_k >= 3 and some two meet (e.g. sum_{i=1..3} R_{k_i} > cap[v] or min two sum > cap[v]).
    # Careful for K4P': pick c in R_y cap R_z, b in R_z - c (need R_z >= 2), a in R_x - {b,c} (need R_x >= 3):
    # 1 a x 0 y c z b 1 is C8. So if all three R >= 3 and R_1 + R_2 + R_3 > cap[v] (then some two intersect -> call them y,z!), IT CLOSES!
    # Wait: check K4P' distinctness! If R_y cap R_z != empty, pick c in R_y cap R_z; then b in R_z - c (R_z >= 2), a in R_x - {b, c} (R_x >= 3):
    # v - a - x - k0 - y - c - z - b - v is C8! YES, requires only R_x, R_y, R_z >= 3 and R_x + R_y + R_z > cap[v] (actually even R_1+R_2+R_3 > cap[v] doesn't guarantee pairwise intersection unless sum > cap[v] -> by pigeonhole inside N_out(v) of size <= cap[v], some element appears in >= 2 of the three sets!! YES!!).
    for K in itertools.combinations(range(u), 4):
        if any((a, b) in F for a, b in itertools.combinations(K, 2)):
            continue
        for v in range(u):
            if v in K: continue
            non_nbrs = [k for k in K if (min(k, v), max(k, v)) in F]
            if len(non_nbrs) == 4:
                Rs = [sl_r(m, cap, k, v) for k in non_nbrs]
                if min(Rs) >= 3 and sum(Rs) > cap[v]:
                    return "K4P"
            elif len(non_nbrs) == 3:
                Rs = [sl_r(m, cap, k, v) for k in non_nbrs]
                if min(Rs) >= 3 and sum(Rs) > cap[v]:
                    return "K4P'"
    return None

def get_bad_vecs(D_val, u, eout):
    cyc_u = CYC_CACHE[u]
    out = []
    for gi, g in ATLAS[u]:
        if u == 7 and eout == 0 and g.number_of_edges() == 0: continue
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        dF = [g.degree(x) for x in range(u)]
        cap = [min(D_val, D_val - (u - 1) + dF[x]) for x in range(u)]
        need = 7 * (D_val - 3) + 1 - (u * (u - 1) // 2 - len(F)) - eout
        if sum(cap) < need: continue
        fe_set = set()
        for L, es in cyc_u:
            fe = tuple(sorted(e for e in es if e in F))
            if L + len(fe) == 8: fe_set.add(fe)
        fe_list = sorted(fe_set, key=len)
        suf = [0] * (u + 1)
        for i in range(u - 1, -1, -1): suf[i] = suf[i + 1] + cap[i]
        def ok_fast(n):
            for fe in fe_list:
                rs = sorted(min(n[a], n[b]) for a, b in fe)
                if all(rs[i] >= i + 3 for i in range(len(fe))): return True
            return False
        cur = [0] * u
        def rec(i, rem):
            if i == u:
                if rem == 0 and not ok_fast(cur):
                    out.append((gi, F, tuple(cur), tuple(cap)))
                return
            lo = max(0, rem - suf[i + 1])
            hi = min(cap[i], rem)
            for v in range(lo, hi + 1):
                cur[i] = v; rec(i + 1, rem - v)
        rec(0, max(need, 0))
    return out

print("=== 1. Cell (7,0) at Delta=9: w70d -> ext7 -> K4P/K4P' ===")
t0 = time.time()
bad70 = get_bad_vecs(9, 7, 0)
after_ext7 = [x for x in bad70 if not extU_closes(7, x[1], x[2], x[3])]
after_k4p7 = [x for x in after_ext7 if k4p_closes(7, x[1], x[2], x[3]) is None]
f70_ext = len({x[0] for x in after_ext7})
f70_k4p = len({x[0] for x in after_k4p7})
print(f"  (7,0) D=9: w70d={len(bad70)} ({len({x[0] for x in bad70})} F) -> ext7={len(after_ext7)} ({f70_ext} F) -> +K4P/K4P'={len(after_k4p7)} ({f70_k4p} F) [{time.time()-t0:.2f}s]")
# Show top F-classes remaining in (7,0)
cnt70 = collections.Counter(x[0] for x in after_k4p7)
print("  Top remaining (7,0) F-classes (atlas_id, count, sample n, G[U] edges):")
for gi, cnt in cnt70.most_common(10):
    samp = next(x for x in after_k4p7 if x[0] == gi)
    gu = [e for e in itertools.combinations(range(7), 2) if e not in samp[1]]
    print(f"    F_id={gi:4d} vecs={cnt:3d} e(G[U])={len(gu):2d} sample_n={samp[2]} cap={samp[3]}")

print("\n=== 2. Cell (6,1) at Delta=9: w6d -> ext6 -> K4P/K4P' ===")
for e in [1, 2, 3]:
    bad6 = get_bad_vecs(9, 6, e)
    a_ext = [x for x in bad6 if not extU_closes(6, x[1], x[2], x[3])]
    a_k4p = [x for x in a_ext if k4p_closes(6, x[1], x[2], x[3]) is None]
    print(f"  (6,1) e={e}: w6d={len(bad6):3d} ({len({x[0] for x in bad6}):2d} F) -> ext6={len(a_ext):3d} ({len({x[0] for x in a_ext}):2d} F) -> +K4P/K4P'={len(a_k4p):3d} ({len({x[0] for x in a_k4p}):2d} F)")

print("\n=== 3. Cell (5,2) at Delta=9: w5 (e=4..7) & Lemma-Q (e=8..10) -> ext5 -> K4P/K4P' ===")
for e in [4, 5, 6, 7]:
    bad5 = get_bad_vecs(9, 5, e)
    a_ext = [x for x in bad5 if not extU_closes(5, x[1], x[2], x[3])]
    a_k4p = [x for x in a_ext if k4p_closes(5, x[1], x[2], x[3]) is None]
    print(f"  (5,2) e={e}: w5={len(bad5):3d} ({len({x[0] for x in bad5}):2d} F) -> ext5={len(a_ext):3d} ({len({x[0] for x in a_ext}):2d} F) -> +K4P/K4P'={len(a_k4p):3d} ({len({x[0] for x in a_k4p}):2d} F)")

print("\n=== 4. Cells (4,2) & (4,3) at Delta=9: wud -> ext4 (exact UCyc 4-connector + all weight-8 cycles) ===")
ext4_by_e = {}
for e in range(9, 18):
    bad4 = get_bad_vecs(9, 4, e)
    a_ext = [x for x in bad4 if not extU_closes(4, x[1], x[2], x[3])]
    ext4_by_e[e] = a_ext
    b10 = get_bad_vecs(10, 4, e)
    a10 = [x for x in b10 if not extU_closes(4, x[1], x[2], x[3])]
    print(f"  u=4 e={e:2d}: D=9 wud={len(bad4):4d} -> ext4={len(a_ext):4d} ({len({x[0] for x in a_ext}):2d} F) | D=10 wud={len(b10):3d} -> ext4={len(a10):3d} ({len({x[0] for x in a10}):2d} F)")

print("\n=== 5. Exact (4,3) Q-list & QH filter & gen43 sizing at Delta=9 ===")
# Enumerate ALL possible Q for T = 3 with e in 10..17 (and e = 9 if ext4[9] nonempty)
# Partitions of T = 3 (sizes of non-singleton components of H-U, sum floor(|Q_i|/2) = 3):
# {7}: connected 7v (e <= 17)
# {6}: connected 6v (e <= 15)
# {5,3}: 5v conn + 3v conn (max e = 10+3 = 13)
# {5,2}: 5v conn + K2 (max e = 10+1 = 11)
# {4,3}: 4v conn + 3v conn (max e = 6+3 = 9)
# {3,3,3}: 3*K3 (max e = 9)
# Wait: what about {4,2} (max 7), {3,3,2} (max 7), {3,2,2} (max 5), {2,2,2} (max 3)? All <= 7 < 9!
conn_by_n = {}
for n in range(2, 8):
    conn_by_n[n] = [g for _, g in ATLAS[n] if nx.is_connected(g)]

def build_Q43(min_e=10, max_e=17):
    Qs = [] # (name, q, cq, shape)
    # {7}
    for idx, g in enumerate(conn_by_n[7]):
        e = g.number_of_edges()
        if min_e <= e <= max_e:
            Qs.append((f"C7_{e}_{idx}", 7, list(g.edges()), "7"))
    # {6}
    for idx, g in enumerate(conn_by_n[6]):
        e = g.number_of_edges()
        if min_e <= e <= max_e:
            Qs.append((f"C6_{e}_{idx}", 6, list(g.edges()), "6"))
    # {5,3}
    for i5, g5 in enumerate(conn_by_n[5]):
        for i3, g3 in enumerate(conn_by_n[3]):
            e = g5.number_of_edges() + g3.number_of_edges()
            if min_e <= e <= max_e:
                cq = list(g5.edges()) + [(a + 5, b + 5) for a, b in g3.edges()]
                Qs.append((f"D53_{e}_{i5}_{i3}", 8, cq, "5+3"))
    # {5,2}
    for i5, g5 in enumerate(conn_by_n[5]):
        e = g5.number_of_edges() + 1
        if min_e <= e <= max_e:
            cq = list(g5.edges()) + [(5, 6)]
            Qs.append((f"D52_{e}_{i5}", 7, cq, "5+2"))
    # {4,3}
    if min_e <= 9:
        for i4, g4 in enumerate(conn_by_n[4]):
            for i3, g3 in enumerate(conn_by_n[3]):
                e = g4.number_of_edges() + g3.number_of_edges()
                if min_e <= e <= max_e:
                    cq = list(g4.edges()) + [(a + 4, b + 4) for a, b in g3.edges()]
                    Qs.append((f"D43_{e}_{i4}_{i3}", 7, cq, "4+3"))
        # {3,3,3}
        Qs.append(("D333_9", 9, [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(6,7),(6,8),(7,8)], "3+3+3"))
    return Qs

def paths_k_q(q, cq, k):
    adj = [0] * q
    for a, b in cq: adj[a] |= (1 << b); adj[b] |= (1 << a)
    P = set()
    for s in range(q):
        stack = [(s, 1 << s, 1)]
        while stack:
            x, mask, d = stack.pop()
            if d == k:
                if s < x: P.add((s, x))
                continue
            rem = adj[x] & ~mask
            while rem:
                lsb = rem & -rem
                y = lsb.bit_length() - 1
                rem ^= lsb
                stack.append((y, mask | lsb, d + 1))
    return P

def qh_check_q(q, cq):
    if q < 7:
        return q, True
    P7 = paths_k_q(q, cq, 7)
    P6 = paths_k_q(q, cq, 6)
    p7_adj = [0] * q
    for a, b in P7: p7_adj[a] |= (1 << b); p7_adj[b] |= (1 << a)
    p6_adj = [0] * q
    for a, b in P6: p6_adj[a] |= (1 << b); p6_adj[b] |= (1 << a)
    free = []
    def enum_free(v, cur, blocked):
        free.append(cur)
        for u in range(v, q):
            if not ((blocked >> u) & 1):
                enum_free(u + 1, cur | (1 << u), blocked | p7_adj[u])
    enum_free(0, 0, 0)
    A = max(m.bit_count() for m in free)
    p6_of = []
    for S in free:
        nb = 0; tmp = S
        while tmp:
            lsb = tmp & -tmp
            nb |= p6_adj[lsb.bit_length() - 1]
            tmp ^= lsb
        p6_of.append(nb)
    def is_cover(mask):
        for a, b in cq:
            if not (((mask >> a) & 1) or ((mask >> b) & 1)): return False
        return True
    pairOK = False
    for i, S in enumerate(free):
        nbS = p6_of[i]
        for j in range(i, len(free)):
            T = free[j]
            if T & nbS: continue
            if is_cover(S | T):
                pairOK = True; break
        if pairOK: break
    return A, pairOK

min_e43 = 9 if len(ext4_by_e[9]) > 0 else 10
Qs43 = build_Q43(min_e=min_e43, max_e=17)
print(f"Total Q's for (4,3) at D=9 (e in {min_e43}..17): {len(Qs43)} by shape: {collections.Counter(s for *_, s in Qs43)}")

# Group ext4_by_e by (e, F_id)
ext4_F = {}
for e in range(min_e43, 18):
    d = collections.defaultdict(list)
    for gi, F, m, cap in ext4_by_e[e]:
        d[gi].append((F, m, cap))
    ext4_F[e] = d

tot_jobs = qh_closed_jobs = open_jobs = 0
open_vecs_total = 0
open_by_e = collections.Counter()
open_vecs_by_e = collections.Counter()
open_by_shape = collections.Counter()
sample_open_43 = []

t0 = time.time()
for name, q, cq, shape in Qs43:
    e = len(cq)
    if not ext4_F[e]: continue
    A, pairOK = qh_check_q(q, cq)
    for gi, vecs in ext4_F[e].items():
        tot_jobs += 1
        if (not pairOK) and all(max(m) > A for _, m, _ in vecs):
            qh_closed_jobs += 1
        else:
            open_jobs += 1
            open_vecs_total += len(vecs)
            open_by_e[e] += 1
            open_vecs_by_e[e] += len(vecs)
            open_by_shape[shape] += 1
            if len(sample_open_43) < 20 or (e in (10, 11, 12, 13, 14, 15, 16, 17) and len([x for x in sample_open_43 if x[0] == e]) < 5):
                sample_open_43.append((e, name, q, cq, shape, gi, vecs[0][0], vecs[0][1]))

print(f"(4,3) D=9 jobs (after ext4): total={tot_jobs}, QH-closed={qh_closed_jobs}, OPEN={open_jobs} jobs ({open_vecs_total} vectors) [{time.time()-t0:.2f}s]")
print("  Compare D=10: after ext4+QH = 82 open jobs (261 vectors)!")
print("  D=9 open (Q,F) jobs by e:", sorted(open_by_e.items()))
print("  D=9 open vectors by e   :", sorted(open_vecs_by_e.items()))
print("  D=9 open jobs by shape  :", dict(open_by_shape))
