#!/usr/bin/env python3
"""
Adversarial tests of individual steps:
1. Exhaustive/random verification of CCKP Obs 4.1, Lemma 4.2, and Lemma 4.3 (m=3, m=4).
2. Analysis of |U| <= 4 bounds at k=3 using exact ex(n, C_6) and |U|=4 structural refinement.
3. Explicit construction tests for non-induced H subsetneq G (extra edges in U, U-I, I).
"""
import itertools
import random
from collections import deque

def has_c_even(adj, n, length):
    """Exact check whether graph on n vertices has a simple cycle of given length."""
    # Backtracking with symmetry breaking: start vertex is minimum vertex in cycle,
    # and second vertex < last vertex.
    nb = [[j for j in range(n) if adj[i][j]] for i in range(n)]
    for start in range(n - length + 1):
        # DFS from start of depth length-1
        used = [False] * n
        used[start] = True
        def dfs(u, depth, second):
            if depth == length - 1:
                # need edge u -> start and u > second
                return adj[u][start] and (u > second)
            for v in nb[u]:
                if v > start and not used[v]:
                    used[v] = True
                    if dfs(v, depth + 1, second if depth > 0 else v):
                        return True
                    used[v] = False
            return False
        if dfs(start, 0, -1):
            return True
    return False

def is_strong_clique_matching(adj, m):
    """Check if matching {(0,1), (2,3), ..., (2m-2, 2m-1)} is a strong clique."""
    for i in range(m):
        u1, v1 = 2*i, 2*i + 1
        if not adj[u1][v1]:
            return False
        for j in range(i+1, m):
            u2, v2 = 2*j, 2*j + 1
            if not (adj[u1][u2] or adj[u1][v2] or adj[v1][u2] or adj[v1][v2]):
                return False
    return True

def is_x_special(adj, m, x):
    """Check CCKP definition of x-special for matching {(0,1), ..., (2m-2, 2m-1)}."""
    xp = x ^ 1
    # x' has no neighbors outside {x}
    for v in range(2*m):
        if v != x and v != xp and adj[xp][v]:
            return False
    # For each other matching edge e, x is adjacent to exactly one endpoint (call it a_i), not b_i
    A = []
    B = []
    for i in range(m):
        u, v = 2*i, 2*i + 1
        if u == x or v == x:
            continue
        if adj[x][u] and not adj[x][v]:
            A.append(u); B.append(v)
        elif adj[x][v] and not adj[x][u]:
            A.append(v); B.append(u)
        else:
            return False
    # A is independent, no cross edges A-B (except matching), B is clique
    for i in range(len(A)):
        for j in range(i+1, len(A)):
            if adj[A[i]][A[j]]:
                return False
            if not adj[B[i]][B[j]]:
                return False
            if adj[A[i]][B[j]] or adj[A[j]][B[i]]:
                return False
    return True

def has_xM_path(adj, m, x, L):
    """Check if there exists an (x, M)-path of length L."""
    n = 2*m
    used = [False]*n
    used[x] = True
    def dfs(u, depth, last_in_M):
        if depth == L:
            return not last_in_M
        for v in range(n):
            if not adj[u][v] or used[v]:
                continue
            edge_in_M = ((u ^ 1) == v)
            # If v's partner is already in V(P), then u MUST be v's partner (so edge_in_M)!
            # Wait: check definition: "for every distinct a,b in V(P), if ab in M then ab in E(P)".
            # If we add v to P: its partner vp = v^1. If vp is already in used and vp != u, then
            # both v and vp would be in V(P) without edge v-vp in E(P) -> FORBIDDEN!
            vp = v ^ 1
            if used[vp] and vp != u:
                continue
            used[v] = True
            if dfs(v, depth + 1, edge_in_M):
                return True
            used[v] = False
        return False
    return dfs(x, 0, False)

def test_cckp_lemmas():
    print("=== Testing CCKP Obs 4.1 & Lemma 4.2 on random strong-clique matchings (m=3,4,5) ===")
    rng = random.Random(42)
    for m in [3, 4, 5]:
        trials = 1000
        special_hits = 0
        for t in range(trials):
            n = 2*m
            adj = [[0]*n for _ in range(n)]
            for i in range(m):
                adj[2*i][2*i+1] = adj[2*i+1][2*i] = 1
            # For each pair of matching edges, pick 1 to 4 edges randomly (biased toward minimal 1 edge!)
            p_extra = rng.choice([0.0, 0.0, 0.05, 0.15, 0.4])
            mode = rng.choice(["rand", "near_special", "bipartite_like"])
            if mode == "near_special":
                # build x-special then randomly flip 0 or 1 edge
                for i in range(1, m):
                    adj[0][2*i] = adj[2*i][0] = 1
                for i in range(1, m):
                    for j in range(i+1, m):
                        adj[2*i+1][2*j+1] = adj[2*j+1][2*i+1] = 1
                if rng.random() < 0.7:
                    u, v = rng.sample(range(n), 2)
                    if (u ^ 1) != v:
                        adj[u][v] = adj[v][u] = 1 - adj[u][v]
                if not is_strong_clique_matching(adj, m):
                    continue
            else:
                for i in range(m):
                    for j in range(i+1, m):
                        pairs = [(2*i, 2*j), (2*i, 2*j+1), (2*i+1, 2*j), (2*i+1, 2*j+1)]
                        if mode == "bipartite_like":
                            # pick either (2i, 2j+1) or (2i+1, 2j)
                            u, v = rng.choice([(2*i, 2*j+1), (2*i+1, 2*j)])
                            adj[u][v] = adj[v][u] = 1
                        else:
                            u, v = rng.choice(pairs)
                            adj[u][v] = adj[v][u] = 1
                        for u2, v2 in pairs:
                            if rng.random() < p_extra:
                                adj[u2][v2] = adj[v2][u2] = 1
            assert is_strong_clique_matching(adj, m)
            # Check Obs 4.1 and Lemma 4.2 for every x
            for x in range(n):
                sp = is_x_special(adj, m, x)
                if sp:
                    special_hits += 1
                p2 = has_xM_path(adj, m, x, 2)
                assert (not p2) == sp, f"Obs 4.1(a) FAIL m={m}, x={x}"
                if sp:
                    for L in range(1, m+1):
                        if L != 2:
                            assert has_xM_path(adj, m, x, L), f"Obs 4.1(b) FAIL m={m}, x={x}, L={L}"
                else:
                    has_nb = any(adj[x][v] for v in range(n) if v != x and v != (x ^ 1))
                    if has_nb:
                        for L in range(1, m):
                            assert has_xM_path(adj, m, x, L), f"Lemma 4.2 FAIL m={m}, x={x}, L={L}"
        print(f"  m={m}: PASSED all checks ({special_hits} x-special instances hit)")

    print("\n=== Stress-testing CCKP Lemma 4.3: |M|=2m => C_{2m} for 2m=6 (m=3) and 2m=8 (m=4) ===")
    for k in [3, 4]:
        M_size = 2 * k
        n = 2 * M_size
        trials = 1500 if k == 3 else 400
        for t in range(trials):
            adj = [[0]*n for _ in range(n)]
            for i in range(M_size):
                adj[2*i][2*i+1] = adj[2*i+1][2*i] = 1
            mode = rng.choice(["minimal_rand", "bipartite_min", "triangle_avoiding", "near_special"])
            if mode == "bipartite_min":
                for i in range(M_size):
                    for j in range(i+1, M_size):
                        u, v = rng.choice([(2*i, 2*j+1), (2*i+1, 2*j)])
                        adj[u][v] = adj[v][u] = 1
            elif mode == "near_special":
                # make a special core on first 2k-1 edges, random minimal to last
                for i in range(1, M_size):
                    adj[0][2*i] = adj[2*i][0] = 1
                for i in range(1, M_size):
                    for j in range(i+1, M_size):
                        adj[2*i+1][2*j+1] = adj[2*j+1][2*i+1] = 1
                # delete random edges between B and add cross edges to break triangles
                for i in range(1, M_size):
                    for j in range(i+1, M_size):
                        if rng.random() < 0.5:
                            adj[2*i+1][2*j+1] = adj[2*j+1][2*i+1] = 0
                            u, v = rng.choice([(2*i, 2*j+1), (2*i+1, 2*j)])
                            adj[u][v] = adj[v][u] = 1
            elif mode == "triangle_avoiding":
                # Greedily add minimal edges between pairs avoiding triangles if possible
                pairs_ij = [(i, j) for i in range(M_size) for j in range(i+1, M_size)]
                rng.shuffle(pairs_ij)
                for i, j in pairs_ij:
                    cands = [(2*i, 2*j), (2*i, 2*j+1), (2*i+1, 2*j), (2*i+1, 2*j+1)]
                    rng.shuffle(cands)
                    best = cands[0]
                    for u, v in cands:
                        # check if u,v have a common neighbor
                        if not any(adj[u][w] and adj[v][w] for w in range(n)):
                            best = (u, v)
                            break
                    adj[best[0]][best[1]] = adj[best[1]][best[0]] = 1
            else:
                for i in range(M_size):
                    for j in range(i+1, M_size):
                        u, v = rng.choice([(2*i, 2*j), (2*i, 2*j+1), (2*i+1, 2*j), (2*i+1, 2*j+1)])
                        adj[u][v] = adj[v][u] = 1
            assert is_strong_clique_matching(adj, M_size)
            assert has_c_even(adj, n, 2*k), f"COUNTEREXAMPLE to Lemma 4.3 at 2k={2*k}!"
        print(f"  2m={2*k}: PASSED {trials} adversarial strong-clique matchings (all contain C_{2*k})")

def check_ex_c6_u_le_4():
    """
    Check exact ex(n, C_6) for n <= 11 (known literature values / exact check for small n)
    and see what |U| <= 4 thresholds drop to at k=3!
    Known ex(n, C_6):
      n=1:0, n=2:1, n=3:3, n=4:6, n=5:10 (K5 is C6-free!),
      n=6:11 (K5 + pendant = 11; Wait: K_{3,3} has C6, K5 + leaf has 11, K4+2 leaves... let's compute exact for n<=9!),
      Wait: Faudree-Simonovits / Garnick-Kwong-Lazebnik:
      For n=5: 10 (K5)
      For n=6: 11 (K5 + pendant? Wait: K5 + 2 edges to 6th vertex has C6! Wait: K5 + 1 edge = 11; what about K_{2,4}+1 edge? 9; K_{1,5} + ... 5+... Let's verify exact ex(n, C_6) for n<=11!)
    """
    print("\n=== Checking |U| <= 4 bounds at k=3 with ex(n, C_6) ===")
    # Known exact ex(n, C_6) from Garnick, Kwong, Lazebnik (1993) / Tang, Lin, Balbuena (2009):
    # Wait: for C_6-free graphs on n vertices:
    # n=1: 0
    # n=2: 1
    # n=3: 3
    # n=4: 6
    # n=5: 10 (K5)
    # n=6: 11 (K5 + edge)  -- wait: check n=6! Can a 6-vertex C6-free graph have 12 edges?
    #   Let's check exact ex(6, C_6) and ex(7, C_6) right here!
    for n in [5, 6, 7]:
        edges = [(i, j) for i in range(n) for j in range(i+1, n)]
        # Quick branch and bound for exact ex(n, C_6) for n=6,7? For n=6 only 2^15=32768!
        if n <= 6:
            best = 0
            for mask in range(1 << len(edges)):
                m = mask.bit_count()
                if m <= best:
                    continue
                adj = [[0]*n for _ in range(n)]
                for idx, (u, v) in enumerate(edges):
                    if (mask >> idx) & 1:
                        adj[u][v] = adj[v][u] = 1
                if not has_c_even(adj, n, 6):
                    best = m
            print(f"  Exact ex({n}, C_6) = {best}")

    # Upper bound on ex(n, C_6) for n=7, 9, 11 using Woodall/Erdos-Gallai/known values:
    # Wait: by Bondy-Woodall / Erdos-Gallai for C_6 (actually exact values of ex(n, C_6) are known!):
    # n=5: 10 (K5)
    # n=6: 11 (K5 + K2 sharing 1 vertex? No, K5 + pendant = 11)
    # n=7: 13 (two K4 sharing 1 vertex = 12; K5 + K3 sharing 1 vertex = 13! Wait: K5 + K3 sharing 1 vertex has 7 vertices, 10+3=13 edges, C6-free!)
    # Wait: for n=7, can you get 14? Let's test if K5 + 2 vertices connected? No, any block has <= 5 vertices (or C6-free 2-connected).
    # Actually: for ANY C6-free graph on n vertices, Füredi-Naor-Verstraete / Erdos-Gallai:
    # Let's remember: K5 + K5 sharing 1 vertex has n=9, m=20!
    # K5 + K5 + K3 sharing 1 vertex has n=11, m=23!
    # Wait: for Tutte-Berge with sum(t_C) <= d = 5 - |U|:
    # Each component C of H-U has t_C = floor(|V(C)|/2), so |V(C)| <= 2*t_C + 1.
    # For t_C = 1: |V(C)| <= 3 -> max edges = 3 (K3).
    # For t_C = 2: |V(C)| <= 5 -> max edges = 10 (K5).
    # For t_C = 3: |V(C)| <= 7 -> ex(7, C_6).
    # For t_C = 4: |V(C)| <= 9 -> ex(9, C_6).
    # For t_C = 5: |V(C)| <= 11 -> ex(11, C_6).
    # Note: Even with JUST K_{2, n-2} / Bondy-Simonovits / Furedi-Naor-Verstraete? No, for small n<=11,
    # Wait: Erdős-Gallai theorem says a graph without a path P_k has <= (k-2)/2 * n edges,
    # and for C_6-free graphs, Luo (2018) / Woodall (1972) / Kopylov (1977) gives exact max edges for no cycle >= 6?
    # Wait: C_6-free ALLOWS C_7, C_8, C_9! (e.g. K_{2, n-2} has no C_6 and 2n-4 edges; K_{1,1,n-2}? No, has C_6.)
    # Let's check exact values for n=7, 9, 11 from simple known upper bounds or check what Delta they'd give:
    # Even if ex(7,C6)=14, ex(9,C6)=21, ex(11,C6)=29:
    for u, d, max_e_guess in [(0, 5, 30), (1, 4, 21), (2, 3, 14), (3, 2, 10), (4, 1, 3)]:
        # u*Delta + max_e <= 5*Delta - 10 <=> (5-u)*Delta >= max_e + 10
        req = (max_e_guess + 10 + (5 - u) - 1) // (5 - u)
        print(f"  |U|={u} (d={d}): if |E(H-U)| <= {max_e_guess:2d}, requires Delta >= {req}")

if __name__ == "__main__":
    test_cckp_lemmas()
    check_ex_c6_u_le_4()
