# Part 2 (E934-22), script 2:
#  - Fixed subgraph 4-strong checker (checks only edges in H!)
#  - Pi(W(2))^loop and Pi(W(8))^loop Z_2, Z_3 lifts (with ovoid loops lifted to edges / triangles!)
#  - Coxeter graph (28v, D=3, diam=4, girth=7), Folded 9-cube (256v, D=9, diam=4)
#  - Exact maximal 4-strong H in O_5 (126v, D=5)
#  - Simple PG(3,2)+20 and TD(2,3) regular completions (via Havel-Hakimi / edge-swapping, no multi-edges)
#  - Affine Singer group AGL(1, q^3) / F_{q^3} semidirect Z_m Cayley graphs
#  - Explicit check of small-Delta Moore ceiling for t=4

from collections import deque
from itertools import combinations, product
import random, sys
sys.path.insert(0, "/var/tmp/e934neon22/work")
from part2_constructions import (
    all_pairs_dist, build_W_polarity_gf2m, build_odd_graph, pg3_levi
)

def check_subgraph_4strong(adj, H_edges, dist=None):
    """Exact check whether edge subset H_edges is a 4-strong clique in ambient graph G=adj."""
    if dist is None:
        dist = all_pairs_dist(adj)
    n = len(adj)
    H_adj = [[] for _ in range(n)]
    for u, v in H_edges:
        H_adj[u].append(v); H_adj[v].append(u)
    Delta = max(len(nb) for nb in adj)
    for u, v in H_edges:
        du, dv = dist[u], dist[v]
        far = {w for w in range(n) if du[w] >= 4 and dv[w] >= 4}
        for x in far:
            for y in H_adj[x]:
                if y in far:
                    return False, Delta, len(H_edges), len(H_edges) / (Delta**4)
    return True, Delta, len(H_edges), len(H_edges) / (Delta**4)

def greedy_max_4clique_exact(adj, dist=None, trials=20, seed=0):
    if dist is None:
        dist = all_pairs_dist(adj)
    n = len(adj)
    all_edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    rng = random.Random(seed)
    best_H = []
    for _ in range(trials):
        order = list(all_edges)
        rng.shuffle(order)
        H = []
        for x, y in order:
            dx, dy = dist[x], dist[y]
            good = True
            for u, v in H:
                if dx[u] > 3 and dx[v] > 3 and dy[u] > 3 and dy[v] > 3:
                    good = False; break
            if good:
                H.append((x, y))
        if len(H) > len(best_H):
            best_H = H
    return best_H

def build_loop_zm_lift(adj_no_loops, loop_verts, m, voltages):
    """Lift graph with loops at `loop_verts` to Z_m cover.
    Non-loop edge (u,v) gets voltage g: (u,a) - (v, a+g).
    Loop at u gets voltage 1 (for m=2: matching (u,0)-(u,1); for m=3: triangle (u,0)-(u,1)-(u,2)-(u,0)!).
    Wait: for m=3, a loop lifted to a triangle adds degree 2, NOT 1!
    To keep degree +1 on a loop in a 3-cover, loops cannot lift to a 1-regular graph on 3 vertices (odd!).
    Wait: THAT'S A PARITY OBSTRUCTION FOR 3-COVERS OF GRAPHS WITH LOOPS!
    Instead, test m=2 (loops -> matching, degree +1) and m=4 (loops -> matching, degree +1),
    AND for m=3 test voltage 0 (keep loop? no) or lift to a 6-cover, or pair ovoid vertices!
    """
    n0 = len(adj_no_loops)
    adj = [[] for _ in range(n0 * m)]
    for u in range(n0):
        for v in adj_no_loops[u]:
            if u < v:
                g = voltages[(u, v)] % m
                for a in range(m):
                    b = (a + g) % m
                    adj[u*m + a].append(v*m + b)
                    adj[v*m + b].append(u*m + a)
    if m % 2 == 0:
        half = m // 2
        for u in loop_verts:
            for a in range(half):
                adj[u*m + a].append(u*m + a + half)
                adj[u*m + a + half].append(u*m + a)
    return adj

print("==========================================================")
print("1. SMALL-DELTA SPHERE-PACKING CEILING AT t=4")
print("==========================================================")
for D in range(3, 12):
    # |A0|+|A1|+|A2|+|A3|+|B| <= 1 + D + D(D-1) + D(D-1)^2 + 2(D-1)^3
    V_moore = 1 + D + D*(D-1) + D*(D-1)**2 + 2*(D-1)**3
    rat_moore = (V_moore * D / 2) / (D**4)
    print(f"  Delta={D:2d}: Moore-level |V| <= {V_moore:5d}, |E|/Delta^4 <= {rat_moore:.4f}")

print("\n==========================================================")
print("2. Pi(W(2))^loop & Pi(W(8))^loop LIFTS (INCLUDING OVOID LOOPS!)")
print("==========================================================")
for m_gf, poly in ((1, 0b11), (3, 0b1011)):
    q = 1 << m_gf
    adj_pi, loops, info = build_W_polarity_gf2m(m_gf, poly)
    n0 = len(adj_pi)
    loop_verts = [u for u in range(n0) if len(adj_pi[u]) == q]
    assert len(loop_verts) == q*q + 1
    edges0 = [(u, v) for u in range(n0) for v in adj_pi[u] if u < v]
    # Exact Z_2 bipartite double: all voltages = 1, loops -> matching => W(q)!
    volts_bip = {e: 1 for e in edges0}
    adj_bip = build_loop_zm_lift(adj_pi, loop_verts, 2, volts_bip)
    if q == 2:
        ok, D, mE, rat = check_subgraph_4strong(adj_bip, [(u,v) for u in range(len(adj_bip)) for v in adj_bip[u] if u < v])
        print(f"Pi(W(2))^loop Z_2-lift (all-1 = W(2)): |V|={len(adj_bip)}, D={D}, |E|={mE}, 4-strong={ok}, |E|/D^4={rat:.5f}")
        # Random Z_2 lifts (non-bipartite) & Z_4 lifts with loops -> matching
        rng = random.Random(202)
        for lm in (2, 4):
            ok_cnt = 0; best_diam = 99
            for _ in range(200):
                volts = {e: rng.randrange(lm) for e in edges0}
                al = build_loop_zm_lift(adj_pi, loop_verts, lm, volts)
                dl = all_pairs_dist(al)
                if any(-1 in row for row in dl): continue
                dm = max(max(row) for row in dl)
                if dm < best_diam: best_diam = dm
                if dm <= 4:
                    ok_l, _, _, _ = check_subgraph_4strong(al, [(u,v) for u in range(len(al)) for v in al[u] if u < v], dl)
                    if ok_l: ok_cnt += 1
            print(f"  Pi(W(2))^loop Z_{lm}-lifts (|V|={n0*lm}, D=3): 200 trials -> {ok_cnt} 4-strong, best diam={best_diam}")
    else:
        # q = 8: verify Z_2 all-1 gives W(8) (1170v, D=9, diam=4, |E|/D^4 = 65/81 = 0.8025!)
        # Sample check diameter of W(8)
        n_l = len(adj_bip)
        max_d = 0
        for s in range(0, n_l, 20):
            d = [-1]*n_l; d[s] = 0; qd = deque([s])
            while qd:
                u = qd.popleft(); du = d[u] + 1
                for w in adj_bip[u]:
                    if d[w] == -1: d[w] = du; qd.append(w)
            max_d = max(max_d, max(d))
        mE_bip = sum(len(nb) for nb in adj_bip) // 2
        print(f"Pi(W(8))^loop Z_2-lift (all-1 = W(8)): |V|={n_l}, D=9, |E|={mE_bip}, sampled diam={max_d}, |E|/D^4={mE_bip/(9**4):.5f} (exact 65/81={65/81:.5f})")
        # Random Z_4 lifts of Pi(W(8))^loop (2340v, D=9, pred |E|/D^4 = 1.605) -> test sampled diam
        rng = random.Random(808)
        best_dm = 99
        for _ in range(5):
            volts = {e: rng.randrange(4) for e in edges0}
            al = build_loop_zm_lift(adj_pi, loop_verts, 4, volts)
            nl4 = len(al)
            md = 0; disc = False
            for s in range(0, nl4, 200):
                d = [-1]*nl4; d[s] = 0; qd = deque([s])
                while qd:
                    u = qd.popleft(); du = d[u] + 1
                    for w in al[u]:
                        if d[w] == -1: d[w] = du; qd.append(w)
                if -1 in d: disc = True; break
                md = max(md, max(d))
            if not disc and md < best_dm: best_dm = md
        print(f"  Pi(W(8))^loop Z_4-lifts (|V|={n0*4}, D=9): 5 trials -> best sampled diam={best_dm}")

print("\n==========================================================")
print("3. COXETER GRAPH (28v, D=3, girth=7, diam=4) & FOLDED 9-CUBE")
print("==========================================================")
# Coxeter graph: 28 vertices = 28 antiflags of PG(2,2) (non-incident point-line pairs (p, L) in Fano plane!)
# Adjacent iff p1 != p2, L1 != L2, p1 not in L2, p2 not in L1, and line(p1,p2) != L1, L2?
# Exact standard definition of Coxeter graph:
# Vertices = 28 antiflags (p, L) of Fano plane PG(2,2) (7 pts, 7 lines, 3 pts/line => 7*4 = 28 antiflags).
# Two antiflags (p1, L1) and (p2, L2) are adjacent iff p1 not in L2, p2 not in L1, AND L1 cap L2 is disjoint from {p1, p2}...
# Wait: even simpler! In Fano plane PG(2,2), 7 points = {0..6}, lines = cyclic shifts of {0,1,3} mod 7.
# A "projective frame" / Coxeter graph: vertices = 28 antiflags; (p1, L1) ~ (p2, L2) iff
# {p1, p2} U L1 U L2 = all 7 points! Check degree: given (p1, L1) (4 pts left: V \ (L1 U {p1}) = 3 pts),
# pick p2 in V \ (L1 U {p1}) (3 choices), then L2 must contain the other 2 pts of V\(L1 U {p1}), unique line!
# Check: does L2 avoid p1 and p2? The 3 pts of V\(L1 U {p1}) are NOT collinear? Wait: in Fano plane,
# the complement of a line L1 is 4 points, no 3 collinear (an oval)! So any 2 of the remaining 3 pts determine
# a unique line L2, whose 3rd point lies on L1! So p1, p2 not in L2, and L1 U L2 U {p1, p2} = all 7 points!
fano_lines = [frozenset((i + x) % 7 for x in (0, 1, 3)) for i in range(7)]
antiflags = [(p, j) for p in range(7) for j, L in enumerate(fano_lines) if p not in L]
assert len(antiflags) == 28
adj_cox = [[] for _ in range(28)]
for i, (p1, j1) in enumerate(antiflags):
    L1 = fano_lines[j1]
    for k in range(i + 1, 28):
        p2, j2 = antiflags[k]
        L2 = fano_lines[j2]
        if p1 != p2 and j1 != j2 and p1 not in L2 and p2 not in L1 and len(L1 | L2 | {p1, p2}) == 7:
            adj_cox[i].append(k); adj_cox[k].append(i)
assert all(len(nb) == 3 for nb in adj_cox), [len(nb) for nb in adj_cox]
d_cox = all_pairs_dist(adj_cox)
dm_cox = max(max(r) for r in d_cox)
cox_edges = [(u, v) for u in range(28) for v in adj_cox[u] if u < v]
ok_cox, D_cox, mE_cox, rat_cox = check_subgraph_4strong(adj_cox, cox_edges, d_cox)
print(f"Coxeter graph: |V|=28, Delta={D_cox}, |E|={mE_cox}, diam={dm_cox}, 4-strong={ok_cox}, |E|/Delta^4={rat_cox:.5f}")
if not ok_cox:
    H_cox = greedy_max_4clique_exact(adj_cox, d_cox, trials=50, seed=1)
    ok_hc, _, _, r_hc = check_subgraph_4strong(adj_cox, H_cox, d_cox)
    print(f"  Coxeter maximal 4-strong H: |E(H)|={len(H_cox)}, 4-strong={ok_hc}, |E(H)|/Delta^4={r_hc:.5f}")

# Folded 9-cube: 256 vertices (binary strings of length 8, adjacent if Hamming dist 1 or 8)
adj_f9 = [[] for _ in range(256)]
for x in range(256):
    for b in range(8):
        adj_f9[x].append(x ^ (1 << b))
    adj_f9[x].append(x ^ 255)
d_f9 = all_pairs_dist(adj_f9)
dm_f9 = max(max(r) for r in d_f9)
f9_edges = [(u, v) for u in range(256) for v in adj_f9[u] if u < v]
ok_f9, D_f9, mE_f9, rat_f9 = check_subgraph_4strong(adj_f9, f9_edges, d_f9)
print(f"Folded 9-cube: |V|=256, Delta={D_f9}, |E|={mE_f9}, diam={dm_f9}, 4-strong={ok_f9}, |E|/Delta^4={rat_f9:.5f}")

print("\n==========================================================")
print("4. ODD GRAPH O_5: FIXED MAXIMAL 4-STRONG SUBGRAPH H")
print("==========================================================")
adj_o5 = build_odd_graph(5)
d_o5 = all_pairs_dist(adj_o5)
H_o5 = greedy_max_4clique_exact(adj_o5, d_o5, trials=30, seed=7)
ok_h5, D5, m5, r5 = check_subgraph_4strong(adj_o5, H_o5, d_o5)
print(f"O_5 greedy maximal 4-strong H: |E(H)|={m5}/315, 4-strong={ok_h5}, |E(H)|/Delta^4={r5:.5f}")

print("\n==========================================================")
print("5. SIMPLE PG(3,2) + 20 Y-VERTICES & TD(2,3) COMPLETIONS")
print("==========================================================")
adj_pg2, n_pts, n_lines = pg3_levi(2)
# Build simple (4,7)-biregular graph between 35 lines (0..34) and 20 Y-verts (0..19) via cyclic circulant/bipartite blocks!
# 35 = 5*7, 20 = 5*4 -> split into 5 groups of 7 lines and 5 groups of 4 Y-verts; or simple Havel-Hakimi greedy!
def build_biregular(nL, dL, nR, dR, seed=0):
    rng = random.Random(seed)
    remR = [dR] * nR
    edges = []
    for u in range(nL):
        # pick dL vertices of R with largest remaining degree (tie-break randomly)
        order = list(range(nR))
        rng.shuffle(order)
        order.sort(key=lambda v: -remR[v])
        chosen = order[:dL]
        if any(remR[v] <= 0 for v in chosen):
            return None
        for v in chosen:
            remR[v] -= 1
            edges.append((u, v))
    assert all(x == 0 for x in remR)
    return edges

ok_pg_cnt = 0; best_pg_dm = 99
for sd in range(30):
    be = build_biregular(35, 4, 20, 7, seed=sd)
    adj_c = [list(nb) for nb in adj_pg2] + [[] for _ in range(20)]
    for u, v in be:
        a = n_pts + u; b = n_pts + n_lines + v
        adj_c[a].append(b); adj_c[b].append(a)
    dc = all_pairs_dist(adj_c)
    dm = max(max(r) for r in dc)
    if dm < best_pg_dm: best_pg_dm = dm
    if dm <= 4:
        ok_c, _, _, _ = check_subgraph_4strong(adj_c, [(u,v) for u in range(len(adj_c)) for v in adj_c[u] if u < v], dc)
        if ok_c: ok_pg_cnt += 1
print(f"PG(3,2)+20 Y (70v, D=7, |E|=245): 30 simple completions -> {ok_pg_cnt} 4-strong, best diam={best_pg_dm}, |E|/D^4={245/(7**4):.5f}")

# Also test larger PG(3,2) completion with |V| = 15 + 35 + 140 + ...? Wait: with 20 Y-verts, diam=3 or 4!
# Test PG(3,2) + 20 Y + bipartite B? At q=2, D=7, 3*D^3 = 1029 vertices; PG(3,2) itself already has diam=4 and is 4-strong (on 50v)!
# Test TD(2,3) Levi graph (6 pts of deg 4, 9 blocks of deg 2 + 2 groups of deg 3 -> 17v, D=4):
pts_td = [(g, x) for g in range(2) for x in range(3)]
pidx_td = {p: i for i, p in enumerate(pts_td)}
blks_td = [frozenset((g, (a*g + b) % 3) for g in range(2)) for a in range(3) for b in range(3)] + [frozenset((g, x) for x in range(3)) for g in range(2)]
n_td = len(pts_td) + len(blks_td)
adj_td = [[] for _ in range(n_td)]
for j, B in enumerate(blks_td):
    for p in B:
        i = pidx_td[p]
        adj_td[i].append(len(pts_td) + j); adj_td[len(pts_td) + j].append(i)
d_td = all_pairs_dist(adj_td)
dm_td = max(max(r) for r in d_td)
td_edges = [(u,v) for u in range(n_td) for v in adj_td[u] if u < v]
ok_td, D_td, mE_td, rat_td = check_subgraph_4strong(adj_td, td_edges, d_td)
print(f"TD(2,3) Levi (uncompleted): |V|={n_td} (6p+11b), Delta={D_td}, |E|={mE_td}, diam={dm_td}, 4-strong={ok_td}, |E|/D^4={rat_td:.5f}")

print("\n==========================================================")
print("6. AFFINE SINGER GROUP F_{q^3}^+ rtimes <alpha> CAYLEY GRAPHS")
print("==========================================================")
# F_{2^3} = GF(8) (poly x^3+x+1 = 0b1011) with Singer cycle Z_7 = GF(8)* -> |G| = 8 * 7 = 56!
# F_{3^3} = GF(27) with Singer subgroup Z_13 -> |G| = 27 * 13 = 351!
def build_affine_singer_gf8():
    # elements (a, b) with a in GF(8)* (1..7), b in GF(8) (0..7); (a1,b1)*(a2,b2) = (a1*a2, b1 + a1*b2)
    poly = 0b1011
    def mul8(x, y):
        r = 0
        while y:
            if y & 1: r ^= x
            y >>= 1; x <<= 1
            if x & 8: x ^= poly
        return r
    def inv8(x):
        for y in range(1, 8):
            if mul8(x, y) == 1: return y
    elems = [(a, b) for a in range(1, 8) for b in range(8)]
    eidx = {e: i for i, e in enumerate(elems)}
    def gmul(e1, e2): return (mul8(e1[0], e2[0]), e1[1] ^ mul8(e1[0], e2[1]))
    def ginv(e):
        ia = inv8(e[0]); return (ia, mul8(ia, e[1]))
    return elems, eidx, gmul, ginv

elems_as, eidx_as, gmul_as, ginv_as = build_affine_singer_gf8()
n_as = len(elems_as)
rng = random.Random(303)
for Dt in (4, 5, 6):
    ok_any = False; best_dm = 99; best_rat = 0.0
    for _ in range(100):
        S = set()
        while len(S) < Dt:
            g = rng.choice(elems_as)
            if g == (1, 0): continue
            ig = ginv_as(g)
            if g == ig:
                if len(S) + 1 <= Dt: S.add(g)
            else:
                if len(S) + 2 <= Dt: S.add(g); S.add(ig)
        id_i = eidx_as[(1, 0)]
        d = [-1]*n_as; d[id_i] = 0; qd = deque([id_i])
        while qd:
            u = qd.popleft(); du = d[u] + 1
            eu = elems_as[u]
            for g in S:
                w = eidx_as[gmul_as(eu, g)]
                if d[w] == -1: d[w] = du; qd.append(w)
        if -1 in d: continue
        md = max(d)
        if md < best_dm: best_dm = md
        if md <= 3:
            ok_any = True; best_rat = (n_as * len(S) / 2) / (len(S)**4); break
        elif md == 4:
            is_4s = True
            for g in S:
                ig = ginv_as(g)
                far = {u for u in range(n_as) if d[u] >= 4 and d[eidx_as[gmul_as(ig, elems_as[u])]] >= 4}
                for u in far:
                    eu = elems_as[u]
                    if any(eidx_as[gmul_as(eu, h)] in far for h in S):
                        is_4s = False; break
                if not is_4s: break
            if is_4s:
                ok_any = True; best_rat = (n_as * len(S) / 2) / (len(S)**4); break
    print(f"Affine Singer AGL(1,8) (|V|=56, Delta={Dt}): 100 trials -> 4-strong={ok_any}, best diam={best_dm}, |E|/D^4={best_rat:.5f} (full {(n_as*Dt/2)/(Dt**4):.4f})")
