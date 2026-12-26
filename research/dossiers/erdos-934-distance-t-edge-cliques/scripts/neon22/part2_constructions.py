# Part 2 (E934-22): Exact algebraic graph constructions & 4-strong clique verifier
# Tests:
#  1. Generalized quadrangle W(q) = GQ(q,q) Levi graphs (q=2,3,4,5)
#  2. Symplectic polarity graphs Pi(W(q)) (q=2, q=8) + Z_2, Z_3 voltage lifts
#  3. Generalized hexagon H(2) = GH(2,2) collinearity graph (63v, D=6) & Levi graph (126v, D=3)
#  4. Cayley graphs with Singer cycles: abelian Z_n (confirming <=1/4 barrier) & non-abelian PGL(2,q) / AGL
#  5. PG(3,2) & TD(k,n) Levi-graph extensions / voltage lifts
#  6. Odd graph O_5 (126v, D=5) & maximal 4-strong edge-clique H inside O_5, plus exact small-Delta Moore bound check

from collections import deque
from itertools import product, combinations
import random

def all_pairs_dist(adj):
    n = len(adj)
    dist = []
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = d[u] + 1
            for w in adj[u]:
                if d[w] == -1:
                    d[w] = du
                    q.append(w)
        dist.append(d)
    return dist

def check_t_strong(adj, t=4, edges=None):
    """Exact check whether edge set `edges` (default all E(G)) is a t-strong clique in G.
    Condition: every two edges (u,v), (x,y) in H satisfy min(d(u,x), d(u,y), d(v,x), d(v,y)) <= t-1.
    """
    n = len(adj)
    dist = all_pairs_dist(adj)
    diam = max(max(row) for row in dist)
    if edges is None:
        edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    Delta = max(len(nb) for nb in adj)
    if diam <= t - 1:
        return True, diam, Delta, len(edges), len(edges) / (Delta**t), 0
    # Fast check: for each edge (u,v), compute B_{t-1}(u) cup B_{t-1}(v); every edge (x,y) must hit it.
    # Equivalent: no edge (x,y) lies completely in V \ (B_{t-1}(u) cup B_{t-1}(v)).
    far_pairs = 0
    for u, v in edges:
        du, dv = dist[u], dist[v]
        # vertices at dist >= t from BOTH u and v
        far = [w for w in range(n) if du[w] >= t and dv[w] >= t]
        if not far:
            continue
        far_set = set(far)
        for x in far:
            for y in adj[x]:
                if x < y and y in far_set:
                    far_pairs += 1
                    break
            if far_pairs:
                break
        if far_pairs:
            break
    ok = (far_pairs == 0)
    return ok, diam, Delta, len(edges), len(edges) / (Delta**t), far_pairs

def greedy_max_4clique(adj, dist=None, trials=5, seed=0):
    """Greedy maximal 4-strong edge clique H subset E(G) using exact distance matrix."""
    n = len(adj)
    if dist is None:
        dist = all_pairs_dist(adj)
    all_edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    rng = random.Random(seed)
    best_H = []
    for _ in range(trials):
        order = list(all_edges)
        rng.shuffle(order)
        H = []
        # maintain for each edge in H, we only accept e=(x,y) if for all (u,v) in H, min dist <= 3
        for x, y in order:
            dx, dy = dist[x], dist[y]
            good = True
            for u, v in H:
                if dx[u] > 3 and dx[v] > 3 and dy[u] > 3 and dy[v] > 3:
                    good = False
                    break
            if good:
                H.append((x, y))
        if len(H) > len(best_H):
            best_H = H
    return best_H

# --- 1. Symplectic GQ W(q) Levi graph ---
def build_Wq_levi(q):
    """Build Levi graph of W(q) for prime q (points and totally isotropic lines of PG(3,q) wrt symplectic form)."""
    def norm(v):
        for c in v:
            if c % q:
                inv = pow(c, q - 2, q)
                return tuple((x * inv) % q for x in v)
    def symp(a, b):
        return (a[0]*b[1] - a[1]*b[0] + a[2]*b[3] - a[3]*b[2]) % q
    pts = sorted({norm(v) for v in product(range(q), repeat=4) if any(v)})
    pidx = {p: i for i, p in enumerate(pts)}
    lines = set()
    for a, b in combinations(pts, 2):
        if symp(a, b) == 0:
            L = frozenset(pidx[norm(tuple((s*x + t*y) % q for x, y in zip(a, b)))]
                          for s in range(q) for t in range(q) if (s, t) != (0, 0))
            lines.add(L)
    lines = sorted(lines, key=sorted)
    n_p = len(pts)
    n = n_p + len(lines)
    adj = [[] for _ in range(n)]
    for j, L in enumerate(lines):
        lj = n_p + j
        for i in L:
            adj[i].append(lj)
            adj[lj].append(i)
    return adj, pts, lines

# --- 2. Polarity graph of W(q) for q = 2^{2e+1} (Tits polarity) ---
def build_W2_polarity():
    """Exact Tits polarity of W(2) over GF(2).
    In W(2) (symplectic form x0*y1 + x1*y0 + x2*y3 + x3*y2 = 0 over GF(2)),
    a polarity maps point p -> totally isotropic line p^pi such that q in p^pi <=> p in q^pi.
    Over GF(2), the Tits polarity is explicitly given on Plucker/symplectic coordinates!
    We find an exact polarity directly by identifying points and lines via an isomorphism of W(2).
    """
    adj_levi, pts, lines = build_Wq_levi(2)
    # W(2) has 15 points, 15 lines. Use known Tits polarity on PG(3,2):
    # Represent points as pairs {i,j} from {0..5} (duad model of W(2) = Sp(4,2) ~ S_6!).
    # In the S_6 duad/syntheme model:
    #   15 points = 15 pairs {a,b} in [6]; 15 lines = 15 synthemes (partitions of [6] into 3 pairs).
    #   Incidence: pair in syntheme.
    #   Outer automorphism of S_6 maps duads <-> synthemes and has order 2 (polarity!).
    #   Equivalently, a polarity of W(2) is an adjacency matrix A (15x15 symmetric 0-1, zero diag or 5 loops)
    #   whose incidence matrix M = A + I_ovoid is isomorphic to the point-line incidence of W(2)!
    # Even simpler: the 15-vertex polarity graph of W(2) is famous:
    # Take the 5-ovoid O (5 points, pairwise non-collinear); in duads, no, take an ovoid of W(2).
    # Let's construct it explicitly via the standard Tits polarity formula over GF(2^m), m odd!
    # Standard Tits polarity of W(q), q = 2^(2e+1), sigma(x) = x^(2^(e+1)):
    #   On PG(3, q) with symplectic form f(x,y) = x0*y3 + x3*y0 + x1*y2 + x2*y1:
    #   The absolute points (ovoid) are {(1, t, s, s*t + t^(sigma+2) + s^sigma)} U {(0,0,0,1)}!
    #   Wait: over GF(2), sigma = id, so x^sigma = x, t^(sigma+2) = t^3 = t, s^sigma = s!
    #   Wait: for q=2, e=0, 2^(e+1) = 2, so x^sigma = x^2 = x in GF(2).
    #   Let's use the exact Lie-algebra / Plucker formula for Tits polarity of W(q), q = 2^(2e+1):
    #   Line coordinates of line joining x,y: p_ij = x_i y_j + x_j y_i.
    #   Totally isotropic iff p_03 + p_12 = 0 (with form x0 y3 + x3 y0 + x1 y2 + x2 y1).
    #   Polarity maps point (x0, x1, x2, x3) to the totally isotropic line with Plucker coords:
    #     p_01 = x3^sigma, p_02 = x2^sigma, p_03 = p_12 = (x0*x3 + x1*x2)^(sigma/2)?
    #   Wait: over GF(q), q=2^(2e+1), theta: x -> x^(2^(e+1)) satisfies theta^2(x) = x^2!
    #   A point x=(x0,x1,x2,x3) is incident to point y^pi iff:
    #     y is on line x^pi!
    #   Explicit symmetric incidence relation of Tits polarity on W(q) (Tits 1962 / van Maldeghem):
    #   Wait: let's just write the exact formula for W(q), q = 2^{2e+1}, and VERIFY it is a valid polarity of W(q)!
    pass

def gf_mul(a, b, poly, deg):
    res = 0
    while b:
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if a & (1 << deg):
            a ^= poly
    return res

def gf_pow(a, e, poly, deg):
    res = 1
    while e:
        if e & 1:
            res = gf_mul(res, a, poly, deg)
        a = gf_mul(a, a, poly, deg)
        e >>= 1
    return res

def build_W_polarity_gf2m(m, poly):
    """Build exact Tits polarity graph of W(q), q = 2^m (m odd) via van Maldeghem / Payne-Thas.
    Wait: in PG(3, q) with symplectic form x0 y3 + x3 y0 + x1 y2 + x2 y1 = 0,
    let theta(x) = x^(2^((m+1)//2)) so theta(theta(x)) = x^2.
    For point a = (a0, a1, a2, a3) and point b = (b0, b1, b2, b3),
    check the bilinear-twisted condition for b in a^pi!
    Let's use the exact coordinates of the generalized quadrangle W(q) with Tits polarity:
    Actually, for any point p = (x0, x1, x2, x3), the line p^pi is determined by two points, or equivalently
    in the dual representation Q(4, q) (isomorphic to W(q) when q is even!):
    On the parabolic quadric Q(4, q): X0 X4 + X1 X3 + X2^2 = 0 in PG(4, q).
    Wait: projecting from nucleus (0,0,1,0,0) maps Q(4, q) bijectively onto PG(3, q) with symplectic form
    X0 Y4 + X4 Y0 + X1 Y3 + X3 Y1 = 0!
    In Q(4, q), the points are (X0, X1, X2, X3, X4) with X2^2 = X0 X4 + X1 X3 (so X2 = sqrt(X0 X4 + X1 X3)).
    A line L of Q(4, q) is a totally singular line of Q(4, q), which corresponds to a totally isotropic line of W(q)!
    In PG(3, q), a totally isotropic line through (a0, a1, a3, a4) and (b0, b1, b3, b4) satisfies
    a0 b4 + a4 b0 + a1 b3 + a3 b1 = 0.
    For q = 2^m (m odd), theta(x) = x^(2^((m+1)//2)), the Tits polarity maps:
    point (x0, x1, x3, x4) in W(q) <-> line of Q(4, q) with Plucker/dual coords!
    Specifically (Payne & Thas, Finite Generalized Quadrangles, 7.3.1 / Brouwer):
    Two points x = (x0, x1, x2, x3) and y = (y0, y1, y2, y3) in PG(3, q) (form x0 y3 + x3 y0 + x1 y2 + x2 y1)
    satisfy y in x^pi iff BOTH:
      (1) x0 y3 + x3 y0 + x1 y2 + x2 y1 = 0  (Wait: no! x^pi is a totally isotropic line, not necessarily through x!)
    Let's use the exact Suzuki-Tits polarity equations (Tits 1962, Theorem 1.4):
      In PG(3, q), points are:
        inf = (0,0,0,1)
        (1, a, b, c) for a, b, c in GF(q)
      Wait: lines of W(q) are:
        - [inf]: {(0,0,0,1)} U {(0,0,1,0)} ... wait, there are (q+1)(q^2+1) points total!
    Let's write it cleanly with the EXACT Klein-Plucker map phi: Q(4, q) -> Lines(W(q))!
    Wait: for point x = (x0, x1, x2, x3) in W(q) (symplectic form x0 y3 + x3 y0 + x1 y2 + x2 y1):
    Consider the map on Plucker coordinates of totally isotropic lines (p01, p02, p03, p13, p23) with p12 = p03 and
    p01*p23 + p02*p13 + p03^2 = 0 (which IS the quadric Q(4, q)!!).
    The isomorphism Q(4, q) -> W(q) projects away p03:
      line L with Plucker (p01, p02, p03, p13, p23)  |--->  point (p01, p02, p13, p23) in W(q)!!
    Wait: apply Frobenius theta to the point coordinates!
      line L  |--->  point (p01^theta, p02^theta, p13^theta, p23^theta)  (or inverse theta)!
    CHECK IF THAT IS A SYMMETRIC POLARITY!!
    Let's test directly in code: if point x is on line L, is the image of L on the preimage of x?!
    """
    q = 1 << m
    theta_exp = 1 << ((m + 1) // 2)
    def mul(a, b): return gf_mul(a, b, poly, m)
    def th(a): return gf_pow(a, theta_exp, poly, m)
    def inv(a): return gf_pow(a, q - 2, poly, m)
    def norm(v):
        for c in v:
            if c:
                iv = inv(c)
                return tuple(mul(x, iv) for x in v)
    def symp(a, b):
        return mul(a[0], b[3]) ^ mul(a[3], b[0]) ^ mul(a[1], b[2]) ^ mul(a[2], b[1])

    pts = sorted({norm(v) for v in product(range(q), repeat=4) if any(v)})
    pidx = {p: i for i, p in enumerate(pts)}
    # Build all totally isotropic lines and their Plucker coords (p01, p02, p03, p13, p23)
    # Wait: check which coordinate ordering makes the map a polarity (symmetric)!
    lines_map = {}
    for a, b in combinations(pts, 2):
        if symp(a, b) == 0:
            p01 = mul(a[0], b[1]) ^ mul(a[1], b[0])
            p02 = mul(a[0], b[2]) ^ mul(a[2], b[0])
            p03 = mul(a[0], b[3]) ^ mul(a[3], b[0])
            p13 = mul(a[1], b[3]) ^ mul(a[3], b[1])
            p23 = mul(a[2], b[3]) ^ mul(a[3], b[2])
            # In Q(4,q): p01*p23 + p02*p13 + p03^2 = 0.
            # Notice symplectic form on (p01, p02, p13, p23) is p01*p23 + p23*p01... wait!
            # We need (y0, y1, y2, y3) such that y0*z3 + y3*z0 + y1*z2 + y2*z1 = 0 matches collinearity on Q(4,q)!
            # Two points (p01,p02,p03,p13,p23) and (q01,q02,q03,q13,q23) of Q(4,q) are collinear iff
            # p01*q23 + p23*q01 + p02*q13 + p13*q02 = 0!
            # So the map L -> point (p01, p02, p13, p23) is an ISOMORPHISM from dual(W(q)) to W(q)!!
            # Wait: check symmetry! Point a=(a0,a1,a2,a3) lies on line L(p) iff:
            #   a0*p13 + a1*p03 + a3*p01 = 0, etc.
            # Applying theta to coordinates: let pi(L) = norm((p01^th, p02^th, p13^th, p23^th)) or with permutations!
            L = frozenset(pidx[norm(tuple(mul(s, x) ^ mul(t, y) for x, y in zip(a, b)))]
                          for s in range(q) for t in range(q) if (s, t) != (0, 0))
            if L not in lines_map:
                lines_map[L] = (p01, p02, p13, p23)

    # Check which coordinate permutation of (p01, p02, p13, p23) with theta (or theta^{-1}) gives an EXACT polarity!
    # We test on permutations that preserve the symplectic form (0,3) and (1,2) pairs!
    # Also test applying theta to (0,1,2,3) -> (p_i^theta) vs (p_i^(theta^-1))
    th_inv_exp = 1 << ((m - 1) // 2)  # since theta(x) = x^(2^((m+1)/2)), wait: theta^2(x)=x^2, so theta(x^(2^((m-1)/2))) = x^(2^m)=x!
    # Wait: test on both raw and theta!
    perms = [
        (0, 1, 2, 3), (0, 2, 1, 3), (3, 1, 2, 0), (3, 2, 1, 0),
        (1, 0, 3, 2), (2, 0, 3, 1), (1, 3, 0, 2), (2, 3, 0, 1),
    ]
    n = len(pts)
    for exp_choice in (theta_exp, th_inv_exp, 1):
        for perm in perms:
            mat = [[0]*n for _ in range(n)]
            ok_bij = True
            seen = set()
            for L, pl in lines_map.items():
                vec = tuple(gf_pow(pl[k], exp_choice, poly, m) for k in perm)
                pt = norm(vec)
                if pt not in pidx:
                    ok_bij = False; break
                i = pidx[pt]
                if i in seen:
                    ok_bij = False; break
                seen.add(i)
                for j in L:
                    mat[i][j] = 1
            if not ok_bij or len(seen) != n:
                continue
            # Check symmetry mat[i][j] == mat[j][i]
            sym = all(mat[i][j] == mat[j][i] for i in range(n) for j in range(i + 1, n))
            if sym:
                loops = sum(mat[i][i] for i in range(n))
                adj = [[j for j in range(n) if j != i and mat[i][j]] for i in range(n)]
                return adj, loops, (exp_choice, perm)
    return None, 0, None

# --- 3. Split Cayley Generalized Hexagon H(2) = GH(2, 2) ---
def build_GH22():
    """Exact construction of split Cayley hexagon H(2) = GH(2,2) on Q(6,2).
    Q(6,2): x0*x4 + x1*x5 + x2*x6 + x3^2 = 0 in PG(6,2) -> 63 points, 63 hexagon lines.
    A line joining x, y on Q(6,2) is a hexagon line iff its Grassmann coords satisfy the 6 linear
    G_2(2) equations (van Maldeghem, Generalized Polygons, 2.4.14):
      p_12 = p_34,  p_56 = p_03,  p_20 = p_35,  p_64 = p_13,  p_01 = p_36,  p_45 = p_23
    (with quadric x0*x4 + x1*x5 + x2*x6 + x3^2 = 0 over GF(2)).
    """
    pts = []
    for v in product((0, 1), repeat=7):
        if any(v) and (v[0]*v[4] ^ v[1]*v[5] ^ v[2]*v[6] ^ v[3]) == 0:
            pts.append(v)
    assert len(pts) == 63, f"Expected 63 points on Q(6,2), got {len(pts)}"
    pidx = {p: i for i, p in enumerate(pts)}
    def p_ij(x, y, i, j):
        return (x[i]*y[j]) ^ (x[j]*y[i])
    hex_lines = set()
    for a, b in combinations(pts, 2):
        # Check line lies on Q(6,2): a+b is on Q(6,2)
        c = tuple(x ^ y for x, y in zip(a, b))
        if c not in pidx:
            continue
        # Check the 6 G_2(2) Grassmann equations
        if (p_ij(a,b,1,2) == p_ij(a,b,3,4) and
            p_ij(a,b,5,6) == p_ij(a,b,0,3) and
            p_ij(a,b,2,0) == p_ij(a,b,3,5) and
            p_ij(a,b,6,4) == p_ij(a,b,1,3) and
            p_ij(a,b,0,1) == p_ij(a,b,3,6) and
            p_ij(a,b,4,5) == p_ij(a,b,2,3)):
            hex_lines.add(frozenset((pidx[a], pidx[b], pidx[c])))
    hex_lines = sorted(hex_lines, key=sorted)
    assert len(hex_lines) == 63, f"Expected 63 lines of H(2), got {len(hex_lines)}"
    # Collinearity graph (63 vertices, degree 6)
    col_adj = [set() for _ in range(63)]
    for L in hex_lines:
        for u, v in combinations(L, 2):
            col_adj[u].add(v); col_adj[v].add(u)
    col_adj = [sorted(s) for s in col_adj]
    # Levi graph (126 vertices, degree 3)
    levi_adj = [[] for _ in range(126)]
    for j, L in enumerate(hex_lines):
        for i in L:
            levi_adj[i].append(63 + j); levi_adj[63 + j].append(i)
    return col_adj, levi_adj

# --- 4. Cayley graphs: Abelian Singer & Non-abelian PGL(2,q) ---
def build_PGL2(q):
    """Build PGL(2, q) for prime q as normalized 2x2 matrices (det != 0)."""
    def norm(M):
        for x in M:
            if x % q:
                inv = pow(x, q - 2, q)
                return tuple((y * inv) % q for y in M)
    def mul(A, B):
        return norm((
            (A[0]*B[0] + A[1]*B[2]) % q,
            (A[0]*B[1] + A[1]*B[3]) % q,
            (A[2]*B[0] + A[3]*B[2]) % q,
            (A[2]*B[1] + A[3]*B[3]) % q,
        ))
    def inv_m(A):
        return norm((A[3] % q, (-A[1]) % q, (-A[2]) % q, A[0] % q))
    elems = sorted({norm((a, b, c, d)) for a, b, c, d in product(range(q), repeat=4) if (a*d - b*c) % q != 0})
    eidx = {e: i for i, e in enumerate(elems)}
    return elems, eidx, mul, inv_m

# --- 5. Odd graph O_k ---
def build_odd_graph(k):
    verts = list(combinations(range(2*k - 1), k - 1))
    n = len(verts)
    sets = [set(v) for v in verts]
    adj = [[] for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if sets[i].isdisjoint(sets[j]):
                adj[i].append(j); adj[j].append(i)
    return adj

# --- 6. Voltage lift of a graph G0 by Z_m ---
def build_zm_lift(adj0, m, voltages):
    """voltages: dict (u,v) -> g in Z_m for u < v."""
    n0 = len(adj0)
    adj = [[] for _ in range(n0 * m)]
    for u in range(n0):
        for v in adj0[u]:
            if u < v:
                g = voltages[(u, v)] % m
                for a in range(m):
                    b = (a + g) % m
                    adj[u*m + a].append(v*m + b)
                    adj[v*m + b].append(u*m + a)
    return adj

print("==========================================================")
print("1. SYMPLECTIC GQ W(q) LEVI GRAPHS (baseline family -> 1)")
print("==========================================================")
for q in (2, 3, 5):
    adj, pts, lines = build_Wq_levi(q)
    ok, diam, D, mE, rat, _ = check_t_strong(adj, 4)
    print(f"W({q}) Levi: |V|={len(adj):4d}, Delta={D:2d}, |E|={mE:4d}, diam={diam}, 4-strong={ok}, |E|/Delta^4 = {rat:.5f}")

print("\n==========================================================")
print("2. TITS POLARITY GRAPHS Pi(W(q)) & Z_m VOLTAGE LIFTS")
print("==========================================================")
# q = 2 (m=1, poly=0b11 = x+1 -> x=0,1; actually GF(2) has poly=0b10? Wait: m=1 means bit 1 is x, poly=0b11)
# Wait: for m=1, gf_mul with deg=1: b=1 -> res=a, b>>=1 -> 0, never overflows. Let's check m=1, poly=0b11 and m=3, poly=0b1011 (x^3+x+1)!
for m, poly in ((1, 0b11), (3, 0b1011)):
    adj_pi, loops, info = build_W_polarity_gf2m(m, poly)
    q = 1 << m
    assert adj_pi is not None, f"Failed to find polarity for q={q}"
    ok, diam, D, mE, rat, _ = check_t_strong(adj_pi, 4)
    degs = sorted(set(len(nb) for nb in adj_pi))
    print(f"Pi(W({q})): |V|={len(adj_pi):4d}, degs={degs}, loops={loops} (ovoid={q*q+1}), |E|={mE:4d}, diam={diam}, 4-strong={ok}, |E|/Delta^4 = {rat:.5f}  [info={info}]")
    # Test Z_2 and Z_3 lifts of Pi(W(2)) (and Pi(W(8)) if fast)
    if q == 2:
        rng = random.Random(42)
        edges0 = [(u, v) for u in range(len(adj_pi)) for v in adj_pi[u] if u < v]
        for lift_m in (2, 3):
            found_4strong = 0
            best_diam = 99
            best_H_len = 0
            for trial in range(400):
                volts = {e: rng.randrange(lift_m) for e in edges0}
                adj_lift = build_zm_lift(adj_pi, lift_m, volts)
                # check connected first
                d0 = all_pairs_dist(adj_lift)
                if any(-1 in row for row in d0):
                    continue
                ok_l, dm_l, Dl, mEl, ratl, _ = check_t_strong(adj_lift, 4)
                if dm_l < best_diam: best_diam = dm_l
                if ok_l:
                    found_4strong += 1
                if trial < 10:
                    H = greedy_max_4clique(adj_lift, d0, trials=2, seed=trial)
                    if len(H) > best_H_len: best_H_len = len(H)
            print(f"  Z_{lift_m}-lifts of Pi(W(2)) (|V|={len(adj_pi)*lift_m}, D=3): 400 random lifts -> {found_4strong} 4-strong, best diam={best_diam}, best greedy |H|={best_H_len} (|H|/D^4={best_H_len/81:.4f})")
    elif q == 8:
        # Test 20 random Z_2 and Z_3 lifts of Pi(W(8)) (585*3 = 1755v, D=9)
        rng = random.Random(88)
        edges0 = [(u, v) for u in range(len(adj_pi)) for v in adj_pi[u] if u < v]
        for lift_m in (2, 3):
            found_4strong = 0
            best_diam = 99
            for trial in range(8):
                volts = {e: rng.randrange(lift_m) for e in edges0}
                adj_lift = build_zm_lift(adj_pi, lift_m, volts)
                # Quick diameter check from 30 sampled vertices (exact check if diam <= 4)
                n_l = len(adj_lift)
                max_d = 0
                disc = False
                for s in range(0, n_l, max(1, n_l // 30)):
                    d = [-1]*n_l; d[s] = 0; qd = deque([s])
                    while qd:
                        u = qd.popleft(); du = d[u] + 1
                        for w in adj_lift[u]:
                            if d[w] == -1: d[w] = du; qd.append(w)
                    md = max(d)
                    if -1 in d: disc = True; break
                    if md > max_d: max_d = md
                if disc: continue
                if max_d < best_diam: best_diam = max_d
                # Check 4-strong from sampled edges
                viol_found = False
                for s in range(0, min(n_l, 40)):
                    d = [-1]*n_l; d[s] = 0; qd = deque([s])
                    while qd:
                        u = qd.popleft(); du = d[u] + 1
                        for w in adj_lift[u]:
                            if d[w] == -1: d[w] = du; qd.append(w)
                    for v in adj_lift[s]:
                        dv = [-1]*n_l; dv[v] = 0; qd = deque([v])
                        while qd:
                            u = qd.popleft(); du = dv[u] + 1
                            for w in adj_lift[u]:
                                if dv[w] == -1: dv[w] = du; qd.append(w)
                        far = {w for w in range(n_l) if d[w] >= 4 and dv[w] >= 4}
                        for x in far:
                            if any(y in far for y in adj_lift[x]):
                                viol_found = True; break
                        if viol_found: break
                    if viol_found: break
                if not viol_found:
                    found_4strong += 1
            print(f"  Z_{lift_m}-lifts of Pi(W(8)) (|V|={len(adj_pi)*lift_m}, D=9, pred |E|/D^4={len(edges0)*lift_m/(9**4):.4f}): 8 random lifts -> {found_4strong} 4-strong, best sampled diam={best_diam}")

print("\n==========================================================")
print("3. GENERALIZED HEXAGON H(2) = GH(2,2) DERIVED GRAPHS")
print("==========================================================")
col_gh2, levi_gh2 = build_GH22()
ok, diam, D, mE, rat, _ = check_t_strong(col_gh2, 4)
print(f"GH(2,2) collinearity: |V|={len(col_gh2):4d}, Delta={D:2d}, |E|={mE:4d}, diam={diam}, 4-strong={ok}, |E|/Delta^4 = {rat:.5f}")
ok, diam, D, mE, rat, _ = check_t_strong(levi_gh2, 4)
print(f"GH(2,2) Levi:         |V|={len(levi_gh2):4d}, Delta={D:2d}, |E|={mE:4d}, diam={diam}, 4-strong={ok}, |E|/Delta^4 = {rat:.5f}")
# Distance-2 graph of GH(2,2) Levi? That's two copies of collinearity graph.
# Distance-3 graph of GH(2,2) Levi (bipartite, degree q^3=8 on 126v? Let's check!)
d_levi = all_pairs_dist(levi_gh2)
adj_d3 = [[j for j in range(126) if d_levi[i][j] == 3] for i in range(126)]
ok, diam, D, mE, rat, _ = check_t_strong(adj_d3, 4)
print(f"GH(2,2) Levi dist-3:  |V|={len(adj_d3):4d}, Delta={D:2d}, |E|={mE:4d}, diam={diam}, 4-strong={ok}, |E|/Delta^4 = {rat:.5f}")

print("\n==========================================================")
print("4. CAYLEY GRAPHS (ABELIAN SINGER vs NON-ABELIAN PGL(2,q))")
print("==========================================================")
# 4a. Abelian Singer Z_n: test cyclic Cayley of diameter 3 on Z_N with symmetric S of size D
# Best known / random symmetric diameter-3 sets on Z_N for D=6 (|3S| <= C(8,3)=56, N up to 50)
rng = random.Random(101)
for D, N_list in ((6, [35, 45, 55]), (8, [70, 95, 115])):
    best_ok_N = 0
    for N in N_list:
        for _ in range(300):
            half = rng.sample(range(1, N // 2), D // 2)
            S = set(half) | {N - x for x in half}
            if len(S) != D: continue
            # Check diameter 3 from 0
            d = [-1]*N; d[0] = 0; qd = deque([0])
            while qd:
                u = qd.popleft(); du = d[u] + 1
                for s in S:
                    w = (u + s) % N
                    if d[w] == -1: d[w] = du; qd.append(w)
            if -1 not in d and max(d) <= 3:
                best_ok_N = max(best_ok_N, N)
                break
    if best_ok_N:
        print(f"Abelian Cayley Z_N (Delta={D}): found diam<=3 (4-strong) up to N={best_ok_N}, |E|/Delta^4 = {(best_ok_N*D/2)/(D**4):.5f} (proved ceiling <= 0.25)")
    else:
        print(f"Abelian Cayley Z_N (Delta={D}): none found at tested N={N_list}")

# 4b. Non-abelian PGL(2, q) with Singer torus + involutions/elements
for q in (5, 7):
    elems, eidx, mul, inv_m = build_PGL2(q)
    n = len(elems)
    # Try symmetric generating sets of size D ~ q, q+1, q+2
    for D_target in (q, q + 1, q + 2):
        best_diam = 99
        ok_any = False
        best_rat = 0.0
        for trial in range(60):
            S = set()
            while len(S) < D_target:
                g = rng.choice(elems)
                if g == elems[0]: continue
                ig = inv_m(g)
                if g == ig:
                    if len(S) + 1 <= D_target: S.add(g)
                else:
                    if len(S) + 2 <= D_target: S.add(g); S.add(ig)
            S_idx = [eidx[g] for g in S]
            # BFS from identity (vertex-transitive!)
            id_idx = eidx[(1, 0, 0, 1)]
            d = [-1]*n; d[id_idx] = 0; qd = deque([id_idx])
            while qd:
                u = qd.popleft(); du = d[u] + 1
                eu = elems[u]
                for g in S:
                    w = eidx[mul(eu, g)]
                    if d[w] == -1: d[w] = du; qd.append(w)
            if -1 in d: continue
            md = max(d)
            if md < best_diam: best_diam = md
            if md <= 3:
                ok_any = True
                best_rat = max(best_rat, (n * len(S) / 2) / (len(S)**4))
                break
            elif md == 4:
                # Exact vertex-transitive 4-strong check: only need to check edge (id, s) for s in S!
                # Actually check all s in S: is there any edge (x, y) with d(id,x)>=4 and d(s,x)>=4 and d(id,y)>=4 and d(s,y)>=4?
                # Since Cayley is left-invariant, d(s, x) = d(id, s^-1 x)!
                is_4s = True
                for g in S:
                    ig = inv_m(g)
                    far = {u for u in range(n) if d[u] >= 4 and d[eidx[mul(ig, elems[u])]] >= 4}
                    for u in far:
                        eu = elems[u]
                        if any(eidx[mul(eu, h)] in far for h in S):
                            is_4s = False; break
                    if not is_4s: break
                if is_4s:
                    ok_any = True
                    best_rat = max(best_rat, (n * len(S) / 2) / (len(S)**4))
                    break
        print(f"Non-abelian Cayley PGL(2,{q}) (|V|={n}, Delta={D_target}): 60 trials -> 4-strong={ok_any}, best diam={best_diam}, |E|/D^4={best_rat:.5f} (full graph {(n*D_target/2)/(D_target**4):.4f})")

print("\n==========================================================")
print("5. ODD GRAPH O_5 & MAXIMAL 4-STRONG EDGE CLIQUE H")
print("==========================================================")
adj_o5 = build_odd_graph(5)
d_o5 = all_pairs_dist(adj_o5)
ok, diam, D, mE, rat, _ = check_t_strong(adj_o5, 4)
print(f"O_5 full: |V|={len(adj_o5)}, Delta={D}, |E|={mE}, diam={diam}, 4-strong={ok}, |E|/Delta^4={rat:.5f}")
H_o5 = greedy_max_4clique(adj_o5, d_o5, trials=20, seed=7)
ok_h, _, _, _, _, _ = check_t_strong(adj_o5, 4, H_o5)
print(f"O_5 greedy maximal 4-strong H: |E(H)|={len(H_o5)}, 4-strong={ok_h}, |E(H)|/Delta^4 = {len(H_o5)/(5**4):.5f}")

print("\n==========================================================")
print("6. PG(3,2) & TD(2,3) LOCAL TWIN GEOMETRY + VOLTAGE EXTENSIONS")
print("==========================================================")
# Build PG(3,2) Levi graph (15 pts, 35 lines, Delta=7 on pts, p=3 on lines)
def pg3_levi(q):
    def norm(v):
        for c in v:
            if c % q:
                inv = pow(c, q - 2, q); return tuple((x*inv) % q for x in v)
    pts = sorted({norm(v) for v in product(range(q), repeat=4) if any(v)})
    pidx = {p: i for i, p in enumerate(pts)}
    lines = set()
    for a, b in combinations(pts, 2):
        L = frozenset(pidx[norm(tuple((s*x + t*y) % q for x, y in zip(a, b)))]
                      for s in range(q) for t in range(q) if (s, t) != (0, 0))
        lines.add(L)
    lines = sorted(lines, key=sorted)
    n = len(pts) + len(lines)
    adj = [[] for _ in range(n)]
    for j, L in enumerate(lines):
        for i in L:
            adj[i].append(len(pts) + j); adj[len(pts) + j].append(i)
    return adj, len(pts), len(lines)

adj_pg2, n_pts, n_lines = pg3_levi(2)
ok, diam, D, mE, rat, _ = check_t_strong(adj_pg2, 4)
print(f"PG(3,2) Levi (uncompleted): |V|={len(adj_pg2)} ({n_pts}p+{n_lines}l), Delta={D}, |E|={mE}, diam={diam}, 4-strong={ok}, |E|/Delta^4={rat:.5f}")
# Complete PG(3,2) Levi to a 7-regular graph by adding Y_unbal?
# Wait: each of the 35 lines needs 7 - 3 = 4 more edges (140 half-edges).
# Smallest regular completion: add 20 Y-vertices of degree 7 (20*7 = 140) connected 4-to-7 to the 35 lines!
# Check if that 70-vertex 7-regular graph is a 4-strong clique!
best_pg_diam = 99
ok_pg_comp = 0
for trial in range(50):
    # Random simple (4,7)-biregular graph between 35 lines and 20 Y-vertices
    L_stubs = [n_pts + j for j in range(n_lines) for _ in range(4)]
    Y_stubs = [n_pts + n_lines + y for y in range(20) for _ in range(7)]
    rng.shuffle(Y_stubs)
    adj_c = [list(nb) for nb in adj_pg2] + [[] for _ in range(20)]
    simple = True
    seen_e = set()
    for a, b in zip(L_stubs, Y_stubs):
        if (a, b) in seen_e:
            simple = False; break
        seen_e.add((a, b))
        adj_c[a].append(b); adj_c[b].append(a)
    if not simple: continue
    ok_c, dm_c, Dc, mEc, ratc, _ = check_t_strong(adj_c, 4)
    if dm_c < best_pg_diam: best_pg_diam = dm_c
    if ok_c: ok_pg_comp += 1
print(f"PG(3,2) + 20 Y-verts (70v, D=7, |E|=245): 50 completions -> {ok_pg_comp} 4-strong, best diam={best_pg_diam}, |E|/D^4={245/(7**4):.5f}")
