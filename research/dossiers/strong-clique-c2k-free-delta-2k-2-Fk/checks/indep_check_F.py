#!/usr/bin/env python3
"""
Completely independent verification of the F_k family for k = 3..6:
  1. Builds the graph directly from Lean's fkAdjOrd(k, a, b) on {0 .. 5k-8}
     and cross-checks against the abstract partition specification in CANDIDATE_F.md.
  2. Checks exact vertex count, edge count, and degree sequence (maxDegree = 2k - 2).
  3. Builds the line graph L(G) explicitly and runs exact BFS from every edge to check
     max_{e1, e2 in E} dist_{L(G)}(e1, e2) <= 2 (all-pairs finite distance <= 2).
  4. Computes the exact set of ALL simple cycle lengths via two independent algorithms:
     (a) Exact raw canonical-start DFS over ALL 5k - 7 vertices (no leaf-pruning assumption).
     (b) Exact bitmask DP over non-leaf vertices (after proving deg(v) < 2 => v not on any cycle).
  5. Verifies exact arithmetic gaps over (2k-1)(Delta-k+1) and G_k.
"""
from collections import deque, Counter

def fk_adj_ord_lean(k: int, a: int, b: int) -> bool:
    assert a < b
    if b < 2:
        return True
    elif b < k + 1:
        return a < 2
    elif b < 3 * k - 3:
        return (2 <= a) and (a < k + 1)
    elif b < 4 * k - 5:
        return a == 0
    else:
        return a == 1

def build_from_lean(k: int):
    n = 5 * k - 7
    adj = [set() for _ in range(n)]
    edges = []
    for a in range(n):
        for b in range(a + 1, n):
            if fk_adj_ord_lean(k, a, b):
                adj[a].add(b)
                adj[b].add(a)
                edges.append((a, b))
    return n, adj, edges

def build_from_spec(k: int):
    W = [0, 1]
    A = list(range(2, k + 1))
    X = list(range(k + 1, 3 * k - 3))
    L0 = list(range(3 * k - 3, 4 * k - 5))
    L1 = list(range(4 * k - 5, 5 * k - 7))
    assert len(W) == 2 and len(A) == k - 1 and len(X) == 2 * k - 4
    assert len(L0) == k - 2 and len(L1) == k - 2
    n = 5 * k - 7
    assert W + A + X + L0 + L1 == list(range(n))
    edges = set()
    # W clique
    edges.add((0, 1))
    # A complete to W and X
    for a in A:
        for w in W:
            edges.add((min(a, w), max(a, w)))
        for x in X:
            edges.add((min(a, x), max(a, x)))
    # leaves at 0 and 1
    for l in L0:
        edges.add((0, l))
    for l in L1:
        edges.add((1, l))
    return sorted(edges)

def check_line_graph_diameter(edges):
    m = len(edges)
    # Line graph adjacency: two distinct edges share an endpoint
    ladj = [[] for _ in range(m)]
    for i in range(m):
        u1, v1 = edges[i]
        for j in range(i + 1, m):
            u2, v2 = edges[j]
            if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2:
                ladj[i].append(j)
                ladj[j].append(i)
    max_dist = 0
    unreachable = 0
    for s in range(m):
        dist = [-1] * m
        dist[s] = 0
        q = deque([s])
        while q:
            cur = q.popleft()
            for nxt in ladj[cur]:
                if dist[nxt] == -1:
                    dist[nxt] = dist[cur] + 1
                    q.append(nxt)
        for d in dist:
            if d == -1:
                unreachable += 1
            elif d > max_dist:
                max_dist = d
    return max_dist, unreachable

def cycle_lengths_raw_dfs(n, adj):
    """Exhaustive DFS over ALL vertices 0..n-1 with canonical minimum vertex s."""
    adj_sorted = [sorted(adj[v]) for v in range(n)]
    lengths = set()
    for s in range(n):
        visited = [False] * n
        visited[s] = True
        def dfs(u, depth):
            for w in adj_sorted[u]:
                if w == s:
                    if depth >= 3:
                        lengths.add(depth)
                elif w > s and not visited[w]:
                    visited[w] = True
                    dfs(w, depth + 1)
                    visited[w] = False
        dfs(s, 1)
    return sorted(lengths)

def cycle_lengths_bitmask_dp(n, adj):
    """Exact bitmask DP over all vertices with degree >= 2."""
    core = [v for v in range(n) if len(adj[v]) >= 2]
    c = len(core)
    idx = {v: i for i, v in enumerate(core)}
    cadj = [[idx[w] for w in adj[v] if w in idx] for v in core]
    lengths = set()
    for s in range(c):
        # dp[mask] = bitmask of reachable endpoints u > s starting from s using vertices in mask (all >= s)
        # To keep mask compact, restrict to vertices >= s
        rem = c - s
        dp = [0] * (1 << rem)
        for w in cadj[s]:
            if w > s:
                dp[1 << (w - s)] |= (1 << (w - s))
        # Also track cycles directly when an endpoint has an edge back to s
        s_nbr_mask = 0
        for w in cadj[s]:
            if w > s:
                s_nbr_mask |= (1 << (w - s))
        for mask in range(1, 1 << rem):
            ends = dp[mask]
            if not ends:
                continue
            pc = mask.bit_count()
            # Cycle length = pc + 1 (mask excludes s)
            if pc >= 2 and (ends & s_nbr_mask):
                lengths.add(pc + 1)
            # Expand from each endpoint in ends
            tmp = ends
            while tmp:
                lsb = tmp & -tmp
                u_rel = lsb.bit_length() - 1
                tmp ^= lsb
                u = s + u_rel
                for w in cadj[u]:
                    if w > s:
                        w_bit = 1 << (w - s)
                        if not (mask & w_bit):
                            dp[mask | w_bit] |= w_bit
    return sorted(lengths)

print("Independent Python verification of F_k for k = 3..6")
print("=" * 72)
for k in range(3, 7):
    n, adj, edges = build_from_lean(k)
    spec_edges = build_from_spec(k)
    assert edges == spec_edges, f"Lean fkAdjOrd != CANDIDATE_F spec at k={k}"
    assert n == 5 * k - 7
    expected_E = 2 * k * k - 2 * k - 1
    assert len(edges) == expected_E

    degs = [len(adj[v]) for v in range(n)]
    deg_counts = Counter(degs)
    expected_delta = 2 * k - 2
    assert max(degs) == expected_delta
    expected_deg_counts = Counter({expected_delta: k + 1, k - 1: 2 * k - 4, 1: 2 * k - 4})
    assert deg_counts == expected_deg_counts, f"deg mismatch at k={k}: {deg_counts} vs {expected_deg_counts}"

    diam, unreach = check_line_graph_diameter(edges)
    assert unreach == 0 and diam <= 2, f"Not strong clique at k={k}: diam={diam}, unreach={unreach}"

    lens_dp = cycle_lengths_bitmask_dp(n, adj)
    lens_dfs = cycle_lengths_raw_dfs(n, adj)
    assert lens_dp == lens_dfs, f"DFS vs DP mismatch at k={k}: {lens_dfs} vs {lens_dp}"
    max_cyc = max(lens_dp)
    assert max_cyc == 2 * k - 1, f"Expected longest cycle {2*k-1}, got {max_cyc}"
    assert all(L < 2 * k for L in lens_dp)

    conj = (2 * k - 1) * (expected_delta - k + 1)
    gk = 2 * k * k - 3 * k + 2
    assert len(edges) - conj == k - 2
    assert len(edges) - gk == k - 3

    print(
        f"k={k}: |V|={n}, |E|={len(edges)}, maxDeg={max(degs)} (dist={dict(sorted(deg_counts.items()))}), "
        f"diam(L(G))={diam} (unreach={unreach}), cycle_lengths={lens_dp}, max_cyc={max_cyc} < {2*k}, "
        f"conj={conj}, G_k={gk}, gap_conj=+{len(edges)-conj}, gap_Gk=+{len(edges)-gk}  [OK]"
    )
print("ALL CHECKS PASSED FOR k = 3..6")
