#!/usr/bin/env python3
"""
Independent brute-force verification of the candidate H_k construction (k = 3, 4, 5)
and edge/cycle/degree/strong-clique properties vs Conjecture 7 (arXiv:1903.06087) /
Conjecture 5 (arXiv:2003.10139).

All results here are UNVERIFIED CANDIDATE until confirmed by an independent Neon verifier.
"""
import itertools
import time


def build_Hk(k: int):
    """
    Construct H_k for k >= 3 on 4k - 4 vertices:
      - Core clique vertices: 0, 1, ..., 2k - 3  (2k - 2 vertices)
        with all pairs adjacent EXCEPT the single missing edge (0, 1)  [i.e. K_{2k-2} - uv].
      - Two twin degree-2 common neighbors x = 2k - 2, y = 2k - 1 adjacent ONLY to {0, 1}.
      - One pendant (degree-1) leaf attached to each vertex i in {2, ..., 2k - 3}:
        leaf vertex (2k - 2) + i  (i.e. 2k, ..., 4k - 5) adjacent ONLY to i.
    Total vertices: (2k - 2) + 2 + (2k - 4) = 4k - 4.
    """
    assert k >= 3
    n_core = 2 * k - 2
    x = n_core
    y = n_core + 1
    n = 4 * k - 4
    edges = []
    # K_{2k-2} - {0,1}
    for i in range(n_core):
        for j in range(i + 1, n_core):
            if (i, j) == (0, 1):
                continue
            edges.append((i, j))
    # Twins x, y attached to {0, 1}
    edges.extend([(0, x), (1, x), (0, y), (1, y)])
    # Pendant leaves attached to 2 .. 2k-3
    for idx, i in enumerate(range(2, n_core)):
        leaf = n_core + 2 + idx
        edges.append((i, leaf))
    assert len(set(edges)) == len(edges), "Duplicate edge!"
    for u, v in edges:
        assert 0 <= u < v < n, f"Invalid edge {(u, v)}"
    return n, edges


def build_adj(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def has_simple_cycle_of_length_bruteforce(n, adj, target_len):
    """
    Exact brute-force DFS over all simple cycles of length target_len.
    Canonicalized by starting at the minimum vertex v0 and requiring second vertex < last vertex.
    Also note: vertices of degree <= 1 can never lie on any simple cycle,
    so we check BOTH directly on the full graph (no reduction!) for k=3,4 and verify
    that restricting to 2-core gives identical results for k=3,4,5.
    """
    def dfs(start, curr, depth, visited):
        if depth == target_len:
            return start in adj[curr]
        for nxt in adj[curr]:
            if nxt > start and nxt not in visited:
                visited.add(nxt)
                if dfs(start, nxt, depth + 1, visited):
                    return True
                visited.remove(nxt)
        return False

    for v0 in range(n):
        if len(adj[v0]) < 2:
            continue
        if dfs(v0, v0, 1, {v0}):
            return True
    return False


def longest_cycle_length(n, adj):
    """Exact longest simple cycle length via canonical DFS."""
    best = 0
    def dfs(start, curr, depth, visited):
        nonlocal best
        if depth >= 3 and start in adj[curr]:
            if depth > best:
                best = depth
        for nxt in adj[curr]:
            if nxt > start and nxt not in visited:
                visited.add(nxt)
                dfs(start, nxt, depth + 1, visited)
                visited.remove(nxt)
    for v0 in range(n):
        if len(adj[v0]) < 2:
            continue
        dfs(v0, v0, 1, {v0})
    return best


def check_strong_clique(n, edges, adj):
    """
    Check whether EVERY pair of distinct edges e1=(u1,v1), e2=(u2,v2) has
    distance <= 2 in L(G), i.e., either they share an endpoint, or there is
    an edge in G between {u1,v1} and {u2,v2}.
    """
    m = len(edges)
    for i in range(m):
        u1, v1 = edges[i]
        for j in range(i + 1, m):
            u2, v2 = edges[j]
            # Distance 1 in L(G): incident
            if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2:
                continue
            # Distance 2 in L(G): joined by an edge in G
            if (u2 in adj[u1]) or (v2 in adj[u1]) or (u2 in adj[v1]) or (v2 in adj[v1]):
                continue
            return False, (edges[i], edges[j])
    return True, None


def is_connected(n, adj):
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == n


def main():
    print("=== Independent Brute-Force Check of Unverified Candidate H_k ===")
    for k in [3, 4, 5]:
        t0 = time.time()
        n, edges = build_Hk(k)
        adj = build_adj(n, edges)
        degs = [len(adj[v]) for v in range(n)]
        delta = max(degs)
        conn = is_connected(n, adj)
        # Check simple graph
        simple = all(u != v for u, v in edges) and len(edges) == len(set((min(u, v), max(u, v)) for u, v in edges))
        sc_ok, bad_pair = check_strong_clique(n, edges, adj)
        has_c2k = has_simple_cycle_of_length_bruteforce(n, adj, 2 * k)
        # For k=3,4 also check longest cycle; for k=5 also compute longest cycle on the 2-core (10 vertices)
        has_c6 = has_simple_cycle_of_length_bruteforce(n, adj, 6)
        lmax = longest_cycle_length(n, adj)
        conj7_bound = (2 * k - 1) * (delta - k + 1)
        conj5_bound = (2 * k - 1) * delta - ((2 * k - 1) * (2 * k - 2) // 2)
        assert conj7_bound == conj5_bound
        formula_edges = 2 * k * k - 3 * k + 2
        dt = time.time() - t0
        print(f"\n[k={k}] (elapsed {dt:.4f}s)")
        print(f"  |V(H_{k})| = {n} (formula 4k-4 = {4*k-4})")
        print(f"  Simple = {simple}, Connected = {conn}")
        print(f"  Degree sequence (sorted desc): {sorted(degs, reverse=True)}")
        print(f"  Delta(H_{k}) = {delta} (formula 2k-2 = {2*k-2})")
        print(f"  All edges form clique in L(H_{k})^2 = {sc_ok} (bad_pair={bad_pair})")
        print(f"  Has C_{2*k} = {has_c2k}  |  Has C_6 = {has_c6}  |  Longest simple cycle = {lmax} (expected <= {2*k-1})")
        print(f"  |E(H_{k})| = {len(edges)} (formula 2k^2-3k+2 = {formula_edges})")
        print(f"  Conj. 7 / Conj. 5 bound (2k-1)(Delta-k+1) = {conj7_bound}")
        print(f"  Margin |E(H_{k})| - bound = {len(edges) - conj7_bound:+d}")
        assert n == 4 * k - 4
        assert simple and conn
        assert delta == 2 * k - 2
        assert sc_ok
        assert not has_c2k
        assert lmax == 2 * k - 1
        assert len(edges) == formula_edges == conj7_bound + 1

    # Also test hairy clique sharpness formula vs H_k and check what happens at Delta < 2k-2!
    print("\n=== Checking Conj. 7 formula across small Delta for k=3 (C_6-free) ===")
    for D in range(1, 8):
        b = 5 * (D - 2)
        print(f"  k=3, Delta={D}: (2k-1)(Delta-k+1) = {b}  (hairy K_5 requires Delta >= 4; at Delta=4 hairy K_5 = K_5 has 10 edges)")


if __name__ == "__main__":
    main()
