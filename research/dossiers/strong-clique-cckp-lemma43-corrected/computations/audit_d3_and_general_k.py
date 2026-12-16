#!/usr/bin/env python3
"""
Independent audit of Direction D §D.2-D.3 inequalities and exact k=3 |U|=5 thresholds.
Explicitly allows r_x^I > 0 (extra G-edges between U and I not in H) and H[U] != G[U].
"""
import itertools
from collections import deque

def all_noniso_graphs(n):
    edges = [(i, j) for i in range(n) for j in range(i+1, n)]
    seen = set()
    res = []
    perms = list(itertools.permutations(range(n)))
    for mask in range(1 << len(edges)):
        # canonical form
        best = None
        adj = [[0]*n for _ in range(n)]
        for idx, (u, v) in enumerate(edges):
            if (mask >> idx) & 1:
                adj[u][v] = adj[v][u] = 1
        # quick degree sequence filter
        canon = None
        for p in perms:
            code = 0
            bit = 0
            for i in range(n):
                pi = p[i]
                for j in range(i+1, n):
                    if adj[pi][p[j]]:
                        code |= (1 << bit)
                    bit += 1
            if canon is None or code < canon:
                canon = code
        if canon not in seen:
            seen.add(canon)
            res.append(adj)
    return res

def complement_components(adj):
    n = len(adj)
    vis = [False]*n
    comps = []
    for i in range(n):
        if not vis[i]:
            q = deque([i])
            vis[i] = True
            c = []
            while q:
                u = q.popleft()
                c.append(u)
                for v in range(n):
                    if v != u and adj[u][v] == 0 and not vis[v]:
                        if not vis[v]:
                            vis[v] = True
                            q.append(v)
            comps.append(c)
    return comps

def has_ham_path(adj, u, v):
    n = len(adj)
    # check if there's a Hamiltonian path from u to v in adj
    others = [x for x in range(n) if x != u and x != v]
    for p in itertools.permutations(others):
        path = (u,) + p + (v,)
        if all(adj[path[i]][path[i+1]] for i in range(n-1)):
            return True
    return False

def all_trees_on_3_in_complement(adj):
    """Return all 3-vertex subtrees (root, child1, child2) or path (a-b-c) in complement(adj)."""
    n = len(adj)
    # Any 3-vertex tree is a P3: center c with two leaves a, b (ac, bc non-edges of G)
    trees = []
    for c in range(n):
        non_nb = [v for v in range(n) if v != c and adj[c][v] == 0]
        for a, b in itertools.combinations(non_nb, 2):
            trees.append((c, a, b))
    return trees

def check_k3_u5():
    graphs = all_noniso_graphs(5)
    print(f"Total non-isomorphic 5-vertex graphs G[U]: {len(graphs)}")
    assert len(graphs) == 34

    # Remember our reduction:
    # Given G[U] and e = (e_0..e_4) with e_x >= 0 and sum(e) <= m_G - 1:
    # (Wait: let's ALSO explicitly check (H[U], s) directly to confirm our reduction!)
    # For each (G[U], e):
    #   deg_G(x) = sum(adj[x])
    #   |N_H(x) cap I| = Delta - deg_G(x) - e_x
    #   |S_x| <= Delta - deg_G(x)  (SAFE bound, allowing r_x^I up to e_x!)
    #   |S_x| >= Delta - deg_G(x) - e_x
    #   For non-edge uv (adj[u][v]==0):
    #     |S_u cap S_v| >= Delta - max(e_u + deg_G(u), e_v + deg_G(v)) - 1  (= lb_cap(u,v))
    #
    # Refutation methods at given Delta:
    # M1 (Pure Sketch: Step 6 tree intersection on 3-vertex tree T in complement, OR Step 7 Ore/Ham path):
    #   - If max_comp >= 3: pick best 3-vertex tree T = (root, a, b) in complement (with root-a, root-b non-edges):
    #     Wait: we can root T at ANY of the 3 vertices!
    #     (i) Root at c (center of P3 a-c-b):
    #         |S_a cap S_b cap S_c| >= |S_c cap S_a| + |S_c cap S_b| - |S_c|
    #                               >= lb_cap(c,a) + lb_cap(c,b) - (Delta - deg_G(c))
    #         WAIT: what if we use Step 6's exact formula |S_c| - |S_c\S_a| - |S_c\S_b|?
    #         Notice |S_c| - (|S_c| - |S_c cap S_a|) - (|S_c| - |S_c cap S_b|) = |S_c cap S_a| + |S_c cap S_b| - |S_c|!
    #         They are IDENTICAL!
    #     (ii) Root at a (leaf of P3 a-c-b):
    #         |S_a cap S_c cap S_b| >= |S_a| - |S_a \ S_c| - |S_c \ S_b|
    #                               = |S_a cap S_c| - |S_c| + |S_c cap S_b|
    #         IDENTICAL AGAIN! Because |S_a| cancels in |S_a| - (|S_a| - |S_a cap S_c|)!
    #     WHOA! Regardless of which vertex you root P3 (a-c-b) at, the tree bound ALWAYS gives:
    #         |S_a cap S_b cap S_c| >= lb_cap(c, a) + lb_cap(c, b) - (Delta - deg_G(c))!
    #     Wait: what if {a, b, c} is a TRIANGLE in complement(G[U])? Then ANY of a, b, c can be the center c!
    #     So maximizing over all triples (c, a, b) with ca, cb non-edges AUTOMATICALLY tries all 3 centers!
    #   - If max_comp <= 2: Ore guarantees Ham path between every non-edge uv!
    #     Refuted iff exists non-edge uv with lb_cap(u, v) >= 1.
    #
    # M1_unsafe (for comparison! What if someone WRONGLY assumed |S_c| = |N_H(c) cap I| = Delta - deg_G(c) - e_c?):
    #     lb_cap(c,a) + lb_cap(c,b) - (Delta - deg_G(c) - e_c)
    #
    # M2 (Stronger C6 patterns, ALL 100% rigorous!):
    #   (a) Any 3-vertex tree (c, a, b) in complement with K_{3,3} bound >= 3
    #   (b) Any non-edge uv with a Hamiltonian u-v path in G[U] and lb_cap(u,v) >= 1
    #   (c) Any P3 (a-w-b) in G[U] and u outside {a,w,b} with ua, ub non-edges,
    #       such that lb_cap(u,a) >= 1, lb_cap(u,b) >= 1, and max(lb_cap(u,a), lb_cap(u,b)) >= 2
    #       (gives C6: u - x - a - w - b - y - u)
    #   (d) Any 2K2 (a-b, c-d) in G[U] with ac, bd non-edges,
    #       such that lb_cap(a,c) >= 1, lb_cap(b,d) >= 1, and max(lb_cap(a,c), lb_cap(b,d)) >= 2
    #       (gives C6: a - b - y - d - c - x - a)
    #   (e) Any triangle (a, b, c) in complement(G[U]) with sorted lb_cap values (L1 <= L2 <= L3)
    #       satisfying L1 >= 1, L2 >= 2, L3 >= 3
    #       (pick x1 in S_a cap S_b, x2 in S_b cap S_c \ {x1}, x3 in S_c cap S_a \ {x1, x2} -> C6!)

    def gen_e_vecs(budget, n=5):
        if n == 1:
            for v in range(budget + 1):
                yield (v,)
            return
        for v in range(budget + 1):
            for rest in gen_e_vecs(budget - v, n - 1):
                yield (v,) + rest

    def test_method(Delta, mode):
        survivors = []
        for gi, adj in enumerate(graphs):
            degs = [sum(row) for row in adj]
            e_G = sum(degs) // 2
            m_G = 10 - e_G
            if m_G == 0:
                continue  # m_G >= 1 required!
            comps = complement_components(adj)
            max_comp = max(len(c) for c in comps)
            trees = all_trees_on_3_in_complement(adj)
            non_edges = [(u, v) for u in range(5) for v in range(u+1, 5) if adj[u][v] == 0]
            ham_non_edges = [(u, v) for (u, v) in non_edges if has_ham_path(adj, u, v)]

            # Precompute P3+u, 2K2, comp-triangles for M2
            p3u_list = []
            for a in range(5):
                for b in range(a+1, 5):
                    for w in range(5):
                        if w != a and w != b and adj[a][w] and adj[w][b]:
                            for u in range(5):
                                if u not in (a, b, w) and adj[u][a] == 0 and adj[u][b] == 0:
                                    p3u_list.append((u, a, w, b))
            m2k2_list = []
            for a, b, c, d in itertools.permutations(range(5), 4):
                if a < c and adj[a][b] and adj[c][d] and adj[a][c] == 0 and adj[b][d] == 0:
                    m2k2_list.append((a, b, c, d))
            comp_tri_list = []
            for a, b, c in itertools.combinations(range(5), 3):
                if adj[a][b] == 0 and adj[b][c] == 0 and adj[a][c] == 0:
                    comp_tri_list.append((a, b, c))

            for e in gen_e_vecs(m_G - 1, 5):
                # Check lb_cap(u,v)
                def lb_cap(u, v):
                    return Delta - max(e[u] + degs[u], e[v] + degs[v]) - 1

                refuted = False
                if mode == "M1_safe":
                    if max_comp >= 3:
                        for c, a, b in trees:
                            val = lb_cap(c, a) + lb_cap(c, b) - (Delta - degs[c])
                            if val >= 3:
                                refuted = True
                                break
                    else:
                        for u, v in non_edges:  # Ore guarantees Ham path!
                            if lb_cap(u, v) >= 1:
                                refuted = True
                                break
                elif mode == "M1_unsafe":
                    if max_comp >= 3:
                        for c, a, b in trees:
                            val = lb_cap(c, a) + lb_cap(c, b) - (Delta - degs[c] - e[c])
                            if val >= 3:
                                refuted = True
                                break
                    else:
                        for u, v in non_edges:
                            if lb_cap(u, v) >= 1:
                                refuted = True
                                break
                elif mode == "M2_safe":
                    # Try all rigorous C6 patterns!
                    for c, a, b in trees:
                        if lb_cap(c, a) + lb_cap(c, b) - (Delta - degs[c]) >= 3:
                            refuted = True
                            break
                    if not refuted:
                        for u, v in ham_non_edges:
                            if lb_cap(u, v) >= 1:
                                refuted = True
                                break
                    if not refuted:
                        for u, a, w, b in p3u_list:
                            la, lb = lb_cap(u, a), lb_cap(u, b)
                            if la >= 1 and lb >= 1 and max(la, lb) >= 2:
                                refuted = True
                                break
                    if not refuted:
                        for a, b, c, d in m2k2_list:
                            l1, l2 = lb_cap(a, c), lb_cap(b, d)
                            if l1 >= 1 and l2 >= 1 and max(l1, l2) >= 2:
                                refuted = True
                                break
                    if not refuted:
                        for a, b, c in comp_tri_list:
                            ls = sorted([lb_cap(a, b), lb_cap(b, c), lb_cap(a, c)])
                            if ls[0] >= 1 and ls[1] >= 2 and ls[2] >= 3:
                                refuted = True
                                break
                if not refuted:
                    survivors.append((gi, m_G, degs, e, max_comp, adj))
        return survivors

    for mode in ["M1_safe", "M1_unsafe", "M2_safe"]:
        print(f"\n=== Mode: {mode} ===")
        for Delta in range(5, 16):
            surv = test_method(Delta, mode)
            if surv:
                # group by graph index
                by_g = {}
                for gi, m_G, degs, e, mc, adj in surv:
                    by_g.setdefault(gi, []).append((m_G, degs, e, mc))
                sample = []
                for gi, lst in list(by_g.items())[:5]:
                    m_G, degs, e, mc = lst[0]
                    sample.append(f"g{gi}(mG={m_G},degs={degs},mc={mc},cnt={len(lst)},ex_e={e})")
                print(f"  Delta={Delta:2d}: {len(surv):5d} surviving (G[U],e) across {len(by_g):2d} graphs | {', '.join(sample)}")
            else:
                print(f"  Delta={Delta:2d}: 0 survivors -> ALL REFUTED!")
                break

    # Also verify directly over all (H[U] subset G[U], s) at Delta=11 and 12 for M1_safe!
    print("\n=== Direct check over all (G[U], H[U] subset G[U], s) at Delta=11, 12, 13 (M1_safe) ===")
    for Delta in [11, 12, 13]:
        surv_cnt = 0
        surv_desc = set()
        for gi, adj in enumerate(graphs):
            edges_G = [(u, v) for u in range(5) for v in range(u+1, 5) if adj[u][v]]
            m_G = 10 - len(edges_G)
            if m_G == 0:
                continue
            degs_G = [sum(row) for row in adj]
            comps = complement_components(adj)
            max_comp = max(len(c) for c in comps)
            trees = all_trees_on_3_in_complement(adj)
            non_edges = [(u, v) for u in range(5) for v in range(u+1, 5) if adj[u][v] == 0]
            for hmask in range(1 << len(edges_G)):
                degs_H = [0]*5
                ex_deg = [0]*5
                m_ex = 0
                for idx, (u, v) in enumerate(edges_G):
                    if (hmask >> idx) & 1:
                        degs_H[u] += 1
                        degs_H[v] += 1
                    else:
                        ex_deg[u] += 1
                        ex_deg[v] += 1
                        m_ex += 1
                max_s = m_G + m_ex - 1
                if 2 * m_ex > max_s:
                    continue
                # s_x >= ex_deg[x], sum(s_x) <= max_s => sum(s_x - ex_deg[x]) <= max_s - 2*m_ex = m_G - m_ex - 1
                rem_budget = m_G - m_ex - 1
                for e in gen_e_vecs(rem_budget, 5):
                    s = tuple(ex_deg[i] + e[i] for i in range(5))
                    def lb_cap_s(u, v):
                        return Delta - max(s[u] + degs_H[u], s[v] + degs_H[v]) - 1
                    refuted = False
                    if max_comp >= 3:
                        for c, a, b in trees:
                            if lb_cap_s(c, a) + lb_cap_s(c, b) - (Delta - degs_G[c]) >= 3:
                                refuted = True
                                break
                    else:
                        for u, v in non_edges:
                            if lb_cap_s(u, v) >= 1:
                                refuted = True
                                break
                    if not refuted:
                        surv_cnt += 1
                        surv_desc.add((gi, m_G, m_ex, tuple(degs_G), s))
        print(f"  Delta={Delta}: {surv_cnt} surviving (G[U], H[U], s) tuples; examples: {sorted(surv_desc)[:5]}")

def check_general_k_inequalities():
    print("\n=== General k >= 3 inequality audit ===")
    for k in range(3, 11):
        # Step 3: |U| <= 2k-2
        d_vals = {}
        for d in range(1, 2*k):
            # ceil(2d + 1 + (2k-1)(k-1)/d)
            num = d*(2*d + 1) + (2*k - 1)*(k - 1)
            d_vals[d] = (num + d - 1) // d
        step3_max = max(d_vals.values())
        closed_step3 = max(2*k*k - 3*k + 4, 5*k - 2)
        assert step3_max == closed_step3, (k, step3_max, closed_step3)
        # Step 6 crude closed form
        s_max = (2*k - 1)*(k - 1) - 1
        step6_crude = k * s_max + 3*k*k - 5*k + 2
        # Step 7 |S_u cap S_v| >= 1 check at step6_crude
        step7_lb = step6_crude - s_max - (3*k - 5)
        assert step7_lb >= 1
        print(f"  k={k:2d} (C_{2*k:2d}-free): Step3 Delta0={step3_max:3d}, Step6 crude Delta0={step6_crude:4d}, Step7 min |S_u cap S_v| at Step6={step7_lb:4d}")

if __name__ == "__main__":
    check_general_k_inequalities()
    check_k3_u5()
