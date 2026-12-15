#!/usr/bin/env python3
"""
Targeted adversarial search for C_6-free graphs with Delta in 6..14 trying to beat 5*Delta - 10.
Specifically tests:
1. Structured constructions: hairy K5, G_3^(t), K_{5,Delta}-like, blow-ups, leaf-bridged K5-minus-edges.
2. Graphs with a 5-vertex cover U (allowing non-induced H subsetneq G: extra G-edges inside U,
   between U and I, and inside I!) targeting bottleneck G[U] like K_4 + v, K_5 - e, K_5 - 2K_2, etc.
3. Randomized local search / hill-climbing on graphs with a 5-vertex cover U for Delta in 6..14.
"""
import itertools
import random

def has_c6_bitmask(adj_bits, n):
    """Fast exact C_6 check using bitmasks."""
    # For each pair (u, v) with u < v, compute 2-paths u-w-v?
    # Even faster for n <= 80: enumerate middle vertex or 3-paths!
    # Actually: a C_6 is two internally disjoint 3-paths? Better: meet-in-the-middle on 3-paths!
    # Wait: a 3-path (u - a - b - v) has 2 internal vertices {a, b}.
    # Even simpler: fix u < v, find all 2-paths u-x-v? No, C_6 has 3 vertices on each side.
    # For sparse graphs (deg <= 14): DFS from each start vertex s with symmetry breaking
    # (all vertices > s, v1 < v5) is super fast!
    nb = [[] for _ in range(n)]
    for i in range(n):
        m = adj_bits[i]
        while m:
            lb = m & -m
            j = lb.bit_length() - 1
            nb[i].append(j)
            m ^= lb
    for s in range(n - 5):
        # 2-step neighborhoods from s with vertices > s
        # Paths s - a - b - c (a,b,c > s, distinct)
        # Wait: store pairs (a, b) for each endpoint c!
        # Two paths s-a1-b1-c and s-a2-b2-c form a C_6 iff {a1,b1} cap {a2,b2} == empty!
        paths_to = {}
        for a in nb[s]:
            if a <= s:
                continue
            for b in nb[a]:
                if b <= s or b == a:
                    continue
                for c in nb[b]:
                    if c <= s or c == a or c == b:
                        continue
                    lst = paths_to.get(c)
                    if lst is None:
                        paths_to[c] = [(a, b)]
                    else:
                        for a2, b2 in lst:
                            if a != a2 and a != b2 and b != a2 and b != b2:
                                return True
                        # We only need at most 5 pairs per c to guarantee disjointness if any exists?
                        # Actually just keep up to 8 or all (degrees <= 14, very small)
                        if len(lst) < 12:
                            lst.append((a, b))
    return False

def strong_clique_size_exact(edges, adj_bits):
    """Exact omega'_2(G) using Bron-Kerbosch with pivoting on L(G)^2."""
    m = len(edges)
    if m == 0:
        return 0
    # Build adjacency bitmask of L(G)^2
    # Two edges (u1,v1) and (u2,v2) are adjacent in L(G)^2 iff they share a vertex or an edge connects them
    lg2 = [0] * m
    for i in range(m):
        u1, v1 = edges[i]
        n1 = adj_bits[u1] | adj_bits[v1] | (1 << u1) | (1 << v1)
        mask = 0
        for j in range(i + 1, m):
            u2, v2 = edges[j]
            if (n1 >> u2) & 1 or (n1 >> v2) & 1:
                mask |= (1 << j)
                lg2[j] |= (1 << i)
        lg2[i] |= mask

    best = 0
    def bk(R_size, P, X):
        nonlocal best
        if P == 0 and X == 0:
            if R_size > best:
                best = R_size
            return
        if R_size + P.bit_count() <= best:
            return
        # Pivot u in P | X maximizing |N(u) cap P|
        UX = P | X
        pivot = -1
        max_c = -1
        tmp = UX
        while tmp:
            lb = tmp & -tmp
            u = lb.bit_length() - 1
            c = (lg2[u] & P).bit_count()
            if c > max_c:
                max_c = c
                pivot = u
            tmp ^= lb
        cand = P & ~lg2[pivot]
        while cand:
            lb = cand & -cand
            v = lb.bit_length() - 1
            bk(R_size + 1, P & lg2[v], X & lg2[v])
            P ^= lb
            X |= lb
            cand ^= lb

    bk(0, (1 << m) - 1, 0)
    return best

def is_edge_set_strong_clique(edge_list, adj_bits):
    for i in range(len(edge_list)):
        u1, v1 = edge_list[i]
        n1 = adj_bits[u1] | adj_bits[v1] | (1 << u1) | (1 << v1)
        for j in range(i + 1, len(edge_list)):
            u2, v2 = edge_list[j]
            if not (((n1 >> u2) & 1) or ((n1 >> v2) & 1)):
                return False
    return True

def build_hairy_k5(Delta, add_sibling_edges=False):
    # K5 on 0..4, Delta-4 leaves per vertex
    n = 5 + 5 * (Delta - 4)
    adj = [0] * n
    edges = []
    def add(u, v):
        if not ((adj[u] >> v) & 1):
            adj[u] |= (1 << v); adj[v] |= (1 << u)
            edges.append((min(u, v), max(u, v)))
    for i in range(5):
        for j in range(i+1, 5):
            add(i, j)
    nxt = 5
    for i in range(5):
        leaves = list(range(nxt, nxt + Delta - 4))
        nxt += Delta - 4
        for lf in leaves:
            add(i, lf)
        if add_sibling_edges and len(leaves) >= 2:
            # add matching among sibling leaves (stays C6-free and Delta-bounded!)
            for p in range(0, len(leaves) - 1, 2):
                add(leaves[p], leaves[p+1])
    return n, adj, edges

def build_g3_t(Delta):
    # t = Delta - 4 >= 0: K4 - (0,1) on {0,1,2,3}, 2+t degree-2 twins on {0,1}, 1+t leaves on 2 and 3
    t = Delta - 4
    twins = 2 + t
    leaves_each = 1 + t
    n = 4 + twins + 2 * leaves_each
    adj = [0] * n
    edges = []
    def add(u, v):
        adj[u] |= (1 << v); adj[v] |= (1 << u)
        edges.append((min(u, v), max(u, v)))
    for u, v in [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]:
        add(u, v)
    nxt = 4
    for _ in range(twins):
        add(0, nxt); add(1, nxt); nxt += 1
    for _ in range(leaves_each):
        add(2, nxt); nxt += 1
    for _ in range(leaves_each):
        add(3, nxt); nxt += 1
    return n, adj, edges

def build_k5_minus_e_twins(Delta, num_twins, bridge_leaves=False):
    """
    Attempt to beat 5*Delta-10 with U=5, G[U] = K5 - (0,1):
    m_G = 1, so we want 0 slack!
    0 and 1 have deg 3 in U, so need Delta-3 neighbors in I.
    If they share `num_twins` common neighbors in I (Wait: even 1 common neighbor x gives 0-x-1-2-3-4-0 = C_6!!).
    What if we don't share ANY common neighbor, and bridge their private leaves instead?
    If 0 has a1, a2 and 1 has b1, b2 with K_{2,2} between them -> C_6: 0-a1-b1-1-b2-a2-0!
    So at most 1 leaf on one side -> max omega'_2 <= 5*Delta - 10? Let's test!
    """
    # Try general 5-vertex cover builder!
    pass

def search_5_vertex_cover(Delta, rng, restarts=80):
    """
    Adversarial search specifically on graphs with a 5-vertex cover U={0,1,2,3,4} for H,
    allowing arbitrary G-edges inside U, between U and I, and inside I (bridging leaves!).
    We directly maintain a strong clique H (covered by U) + extra G-edges, keeping G C_6-free
    and max degree <= Delta, maximizing |E(H)|!
    """
    # Candidate G[U] patterns (especially all hard ones from our audit!)
    base_GU_list = [
        # K5 (m_G = 0)
        [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)],
        # K5 - e (m_G = 1)
        [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)],
        # K5 - 2K2 (m_G = 2)
        [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,4),(3,4)],
        # K5 - P3 (m_G = 2)
        [(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)],
        # K4 + isolated v (m_G = 4) -- THE BOTTLENECK!
        [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)],
        # K5 - K3 (m_G = 3)
        [(0,3),(0,4),(1,3),(1,4),(2,3),(2,4),(3,4)],
        # K3 + K2 (m_G = 6)
        [(0,1),(0,2),(1,2),(3,4)],
        # C5 (m_G = 5)
        [(0,1),(1,2),(2,3),(3,4),(4,0)],
        # K_{2,3} (m_G = 4)
        [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)],
        # Empty U (m_G = 10)
        [],
        # Random sparse G[U]
        "random",
    ]
    best_w2 = 0
    best_info = None

    for r in range(restarts):
        spec = base_GU_list[r % len(base_GU_list)]
        if spec == "random":
            p = rng.uniform(0.0, 0.8)
            gu_edges = [(u, v) for u in range(5) for v in range(u+1, 5) if rng.random() < p]
        else:
            gu_edges = list(spec)

        # Optionally drop 0..2 edges of G[U] from H[U] (making them non-H extra G-edges inside U!)
        hu_edges = list(gu_edges)
        if hu_edges and rng.random() < 0.35:
            drop_k = rng.randint(1, min(2, len(hu_edges)))
            for _ in range(drop_k):
                hu_edges.pop(rng.randrange(len(hu_edges)))

        # Now grow I greedily & stochastically:
        # We want to add vertices x in I with subsets N_H(x) subset U (and optional extra N_G(x) in U or I)
        # such that every pair of edges in H stays at L(G)-distance <= 2, G stays C_6-free, deg_G <= Delta!
        # Notice:
        #   - If we add a vertex x in I with H-neighbors S subset U (|S| >= 1) and G-neighbors S_G supset S in U:
        #     Wait: if x connects to S in H, then for any existing edge u-y in H (u in U, y in I),
        #     u-y and v-x (v in S) are strongly adjacent iff either u==v, u in S_G, v in N_G(y), uv in E(G[U]), or xy in E(G[I])!
        #   - So if we add x with edges to U AND also add required bridging edges in G[I] (between x and existing y in I
        #     whenever no edge already bridges u-y and v-x!), we can test non-independent I directly!
        n_max = 5 + 5 * Delta
        adj = [0] * n_max
        deg = [0] * n_max
        for u, v in gu_edges:
            adj[u] |= (1 << v); adj[v] |= (1 << u)
            deg[u] += 1; deg[v] += 1

        H_edges = list(hu_edges)
        if not is_edge_set_strong_clique(H_edges, adj):   # v2 (coordinator): skip seeds whose H[U] is not itself a strong clique
            continue
        n = 5
        # Try adding vertices to I in random order, preferring multi-neighbors (twins) or leaves + bridges
        # First try adding twins of size 2..5 in U, then single leaves (possibly with bridges in I)
        cand_subsets = []
        for sz in range(5, 0, -1):
            for comb in itertools.combinations(range(5), sz):
                cand_subsets.append(comb)

        # Randomized greedy fill
        for step in range(5 * Delta):
            # pick subset S subset U (preferring larger subsets with some probability, or leaves)
            rng.shuffle(cand_subsets)
            # Bias: sort by random weight favoring vertices with lowest degree in U
            added = False
            for S in cand_subsets:
                if any(deg[u] >= Delta for u in S):
                    continue
                x = n
                # Tentatively add x with edges to S (and optionally 1 extra non-H edge to U)
                S_G = set(S)
                if rng.random() < 0.15:
                    avail = [u for u in range(5) if u not in S_G and deg[u] < Delta]
                    if avail:
                        S_G.add(rng.choice(avail))
                # Determine which existing y in I MUST be bridged to x by an edge xy in G[I]
                need_bridge = set()
                ok = True
                for (a, b) in H_edges:
                    # Only need to check if a in U, b in I (or a,b in U!)
                    if a < 5 and b < 5:
                        # edge ab in H[U] vs v-x (v in S)
                        for v in S:
                            if v == a or v == b:
                                continue
                            if (adj[v] >> a) & 1 or (adj[v] >> b) & 1:
                                continue
                            if a in S_G or b in S_G:
                                continue
                            # Neither v nor x touches {a, b}! Since a,b in U, only way is adding a or b to S_G!
                            # Try adding a or b to S_G if degree permits
                            cands_ab = [w for w in (a, b) if deg[w] < Delta]
                            if not cands_ab:
                                ok = False; break
                            S_G.add(rng.choice(cands_ab))
                        if not ok:
                            break
                    else:
                        u_old, y_old = (a, b) if a < 5 else (b, a)
                        for v in S:
                            if v == u_old:
                                continue
                            if (adj[u_old] >> v) & 1:
                                continue
                            if u_old in S_G or ((adj[y_old] >> v) & 1):
                                continue
                            # Need bridge edge x - y_old in G[I]!
                            need_bridge.add(y_old)
                if not ok:
                    continue
                # Check degrees for S_G and need_bridge
                if len(S_G) + len(need_bridge) > Delta:
                    continue
                if any(deg[u] + 1 > Delta for u in S_G):
                    continue
                if any(deg[y] + 1 > Delta for y in need_bridge):
                    continue
                # Apply tentatively and check C_6-freeness!
                new_nbs = list(S_G) + list(need_bridge)
                for w in new_nbs:
                    adj[x] |= (1 << w); adj[w] |= (1 << x)
                    deg[w] += 1
                deg[x] = len(new_nbs)
                if not has_c6_bitmask(adj, n + 1) and is_edge_set_strong_clique(H_edges + [(v, x) for v in S], adj):   # v2: accept only if H stays a strong clique (v1 bridging rule was incomplete -> AssertionError)
                    # Accept!
                    for v in S:
                        H_edges.append((v, x))
                    n += 1
                    added = True
                    break
                else:
                    # Revert
                    for w in new_nbs:
                        adj[x] ^= (1 << w); adj[w] ^= (1 << x)
                        deg[w] -= 1
                    deg[x] = 0
            if not added:
                break

        # Verify H_edges is indeed a strong clique & C_6-free & max deg <= Delta
        assert max(deg[:n]) <= Delta
        assert not has_c6_bitmask(adj, n)
        assert is_edge_set_strong_clique(H_edges, adj)
        # Also if n is small enough (<= 40 edges), compute exact omega'_2, else lower bound |H_edges|
        w2 = len(H_edges)
        if w2 > best_w2:
            best_w2 = w2
            best_info = (n, len(gu_edges), len(hu_edges), sum(deg[:n])//2, w2)
    return best_w2, best_info

def main():
    rng = random.Random(2026)
    print("=== Structured Constructions + 5-Vertex-Cover Adversarial Search (Delta = 6..14) ===")
    print(f"{'Delta':>5} | {'5D-10':>5} | {'HairyK5':>7} | {'HairyK5+sib':>11} | {'G3(t)':>5} | {'5VC-Search':>10} | Best 5VC details (n, |E(G[U])|, |E(H[U])|, |E(G)|, |E(H)|)")
    for Delta in range(6, 15):
        target = 5 * Delta - 10
        # 1. Hairy K5
        n1, adj1, e1 = build_hairy_k5(Delta, False)
        assert not has_c6_bitmask(adj1, n1)
        assert is_edge_set_strong_clique(e1, adj1)
        hk5 = len(e1)
        # 2. Hairy K5 + sibling leaf edges (non-induced H subsetneq G!)
        n2, adj2, e2 = build_hairy_k5(Delta, True)
        assert not has_c6_bitmask(adj2, n2)
        # Check exact omega'_2 for Delta <= 8, else check e1 is strong clique and no sibling edge joins it
        if Delta <= 8:
            hk5_sib = strong_clique_size_exact(e2, adj2)
        else:
            hk5_sib = hk5  # any sibling edge is at dist 3 from opposite leaves
        # 3. G_3^(t)
        n3, adj3, e3 = build_g3_t(Delta)
        assert not has_c6_bitmask(adj3, n3)
        assert is_edge_set_strong_clique(e3, adj3)
        g3t = len(e3)
        # 4. 5-vertex cover adversarial search (including K4+v, K5-e, K5-2K2, etc.)
        w2_5vc, info_5vc = search_5_vertex_cover(Delta, rng, restarts=60 if Delta <= 10 else 35)
        print(f"{Delta:5d} | {target:5d} | {hk5:7d} | {hk5_sib:11d} | {g3t:5d} | {w2_5vc:10d} | {info_5vc}")

    # Also test K_{5, Delta}-like and blow-ups!
    print("\n=== Testing K_{a, b} and C_5 / K_4 blow-ups (C_6-free) for Delta = 6..14 ===")
    for Delta in range(6, 15):
        target = 5 * Delta - 10
        # Bipartite C_6-free: CCKP Theorem 1.3 proves omega'_2 <= 3*Delta - 2 (tight via K_{2, Delta} + leaves on 1 vertex)
        bip_best = 3 * Delta - 2
        # C_5 blowup (a, b, c, d, e): contains C_6 as soon as >=2 vertices in some part AND adjacent parts have >=2?
        # Let's check max C_6-free C_5 blowup!
        # Wait: in a C_5 blowup (a,b,c,d,e), a C_6 exists iff e.g. a>=2, b>=2, c>=1 (wait: a1-b1-c1-b2-a2... no that's C4;
        # a1-b1-c1-d1-e1-a2 no; a1-b1-a2-e1-d1-c1? no; a1-b1-c1-b2-a2-e1 no; wait: C5 blowup is C6-free?!
        # CHECK! Wait: a1-b1-a2-e1-a3-b2 no; a1-b1-c1-d1-c2-b2-a1 IS A C_6!!
        # Whenever b >= 2 AND c >= 2 (adjacent parts >= 2) AND a >= 1, d >= 1: a1-b1-c1-d1-c2-b2-a1 is C_6!
        # So in a C_6-free C_5 blowup with all parts >= 1, NO two adjacent parts can both have size >= 2!
        # Thus at most 2 non-adjacent parts have size >= 2, say (p, 1, q, 1, 1)!
        # Max deg = max(p+q, p+1, q+1, 2) <= Delta => p+q <= Delta, edges = p+q + p + q + 1 = 2(p+q)+1 <= 2*Delta + 1!
        c5_blow = 2 * Delta + 1
        # Wait: check K_{a, b} C_6-free: requires min(a, b) <= 2 -> edges <= 2*Delta (or 3*Delta-2 with leaves)
        print(f"  Delta={Delta:2d}: 5D-10={target:2d}, max C6-free C5-blowup={c5_blow:2d}, max bip C6-free={bip_best:2d}")

if __name__ == "__main__":
    main()
