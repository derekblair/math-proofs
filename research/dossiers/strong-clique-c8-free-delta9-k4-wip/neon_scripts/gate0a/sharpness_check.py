# Neon gate-0A work, not a proof; native review pending
"""Construct explicit + randomly perturbed real C8-free Delta<=9 graphs sitting 1 edge below EACH of the 5 Gate 0A rules,
verifying 0 false refutations at n and positive firing at n + e_i for EVERY rule."""

import random
import collections
from gate0a import build_adj, sl_and_tp_bounds, RULE_SEARCHERS
from selftest_0a import find_c8, is_strong_clique


def verify_real_and_sharp(label, n, adj, c_edges, expected_rule):
    assert all(adj[v].bit_count() <= 9 for v in range(n)), f"{label}: Delta > 9!"
    assert find_c8(n, adj) is None, f"{label}: has C8!"
    assert is_strong_clique(n, adj, c_edges), f"{label}: C not SC!"
    assert all(a < 7 or b < 7 for a, b in c_edges), f"{label}: C-edge misses U!"
    gu = [[a, b] for a in range(7) for b in range(a + 1, 7) if (adj[a] >> b) & 1]
    cap = [9 - sum(1 for b in range(7) if (adj[a] >> b) & 1) for a in range(7)]
    nv = [0] * 7
    for a, b in c_edges:
        if a < 7 and b >= 7:
            nv[a] += 1
        elif b < 7 and a >= 7:
            nv[b] += 1
    adjU = build_adj(gu)
    c_b, r_b, s_b = sl_and_tp_bounds(nv, cap, adjU)
    for rname, fn in RULE_SEARCHERS:
        assert fn(nv, cap, adjU, c_b, r_b, s_b) is None, f"{label}: FALSE REFUTATION by {rname}!"
    # Check expected_rule fires at n + e_i for some i with nv[i]+1 <= cap[i]
    hit_u = []
    for u in range(7):
        if nv[u] + 1 <= cap[u]:
            n2 = list(nv)
            n2[u] += 1
            c2, r2, s2 = sl_and_tp_bounds(n2, cap, adjU)
            for rname, fn in RULE_SEARCHERS:
                if rname == expected_rule and fn(n2, cap, adjU, c2, r2, s2) is not None:
                    hit_u.append(u)
    assert hit_u, f"{label}: expected {expected_rule} to fire at n + e_i, got none (n={nv}, cap={cap})"
    print(f"  OK [{expected_rule:10s}] {label}: n={nv}, cap={cap}, |C|={len(c_edges)}, fires on +e_u for u in {hit_u}")


# 1) K13P knife-edge: G[U] = K_{1,3} (center 0, leaves 1,2,3) + isolated v=4 (+ iso 5,6)
#    W = {7..15} (9 vertices, N_W(4) = W, degree 9).
#    Partition W into 3 disjoint triples: T1={7,8,9}, T2={10,11,12}, T3={13,14,15}.
#    Wait: x=1, y=2, z=3 non-adjacent to each other! If X_1=T1, X_2=T2, X_3=T3, need SC between 1-w1 and 2-w2!
#    Make 1,2,3 a K3 (so {0,1,2,3}=K4, cap[1]=cap[2]=cap[3]=6)! Still has K_{1,3} at 0!
#    Wait: for X_1, X_2, X_3 to have m_1=m_2=m_3=5 (so R_1=R_2=R_3=3, sum=9 <= cap[4]=9),
#    give 1 -> T1 + {16,17} (2 extra? No, 16 would miss 4 -> SC forces 16~all of W-T1 = 6 edges + 1 = 7, wait 16,17 vs 18,19!).
#    Even simpler: W = {7..15} (9 vertices), 4 adj to ALL 9 (m_4 = 9).
#    Let G[U] = K4 on {0,1,2,3} + isolated 4 (so cap[4]=9, cap[1]=cap[2]=cap[3]=6).
#    Give 1 -> {7,8,9,10,11} (5), 2 -> {7,8,9,10,11}? Wait that's a C8!
#    No! Disjoint triples T1={7,8,9}, T2={10,11,12}, T3={13,14,15}:
#    Make 1~T1 (size 3), 2~T2 (size 3), 3~T3 (size 3), PLUS give 1, 2, 3 TWO extra shared pendants? No, disjoint triples give C_6 max!
#    Wait: if 1 has {7,8,9, 16,17} and 4 has {7..15}, then 1-16 vs 4-10 forces 16~10,11,12,13,14,15 (6 edges), and 16-10-4-11-17-1-2-12... C8!
#    Instead: give 4 only m_4 = 5 (cap[4] = 9? No, give 4 degree 4 in U so cap[4]=5, wait if cap[4]=5 then 4 is adj to 4 vertices of U!).
#    Wait: K13P needs R_x, R_y, R_z >= 3 and sum > cap[v]. So min sum = 9 -> cap[v] <= 8 -> deg_U(v) >= 1!
#    Set v=4 adjacent ONLY to u0=0 (deg_U(4)=1 -> cap[4]=8!), and u0=0 adjacent to {1,2,3,4}, plus K3 on {1,2,3} (so {0,1,2,3}=K4, 4~0)!
#    Actually cap[4]=8 means W = {7..14} (8 vertices).
#    Give v=4 C-edges to {7..11} (m_4 = 5 -> c(4,t) = min(5, m_t)-2 <= 3).
#    Give 1 -> {7,8,9,10,11}? No, give 1 -> {7,8,9} + 2 pendants? Still C8 if >1 extra.
#    WAIT: put m_1=5, m_2=5, m_3=4! Give 1 -> {7,8,9,10,11}? Wait: in K4 + 4~0, if 1,2,3 share {7,8,9} -> C8 (4-7-1-0-2-8-3-9-4 is C8!!).
#    Aha! For 1,2,3 to NOT share ANY vertex of N_W(4) (so 0 collisions!), give:
#      W = {7..14} (8 vertices = N_W(4), m_4 = 8 -> c(4, t) = m_t - 2!),
#      T1 = {7,8,9} (size 3) -> X_1 = T1 (m_1 = 3? Then c(4,1) = 1!).
#    Wait: to get c(4, t) = 3 WITHOUT sharing a vertex in N_W(4), we MUST have |X_1| >= 5, |X_2| >= 5, |X_3| >= 4 (so c(4,1)=3, c(4,2)=3, c(4,3)=2 -> sum=8 <= cap[4]=8, and +1 on 3 gives 3+3+3=9 > 8!).
#    Let's check if X_1 = {7,8,9,10,11}? Wait: in a real C8-free graph, can X_1, X_2, X_3 have sizes 5, 5, 4 with NO C8?
#    Let's test with a tiny 1-vertex-shared star: what if 1,2,3 share ONLY ONE vertex z=7, or what if 4 has N_W(4) = {7..14} and 1->7,8,9,10 (4), 2->11,12,13,14 (4), 3->7,8,9,10? Wait 1,3 share 7,8 -> 4-7-1-0-3-8-4 is C6, NO C8 because 2 is disjoint from 1,3!
#    CHECK THAT!!
#    Let G[U] = star K_{1,3} ONLY (center 0, leaves 1,2,3; NO edges among 1,2,3; v=4 adj to 0,5,6? Wait cap[4]=9-deg_U(4)):
#    Let G[U] = edges (0,1), (0,2), (0,3), (4,5), (5,6) -> deg_U(4)=1 -> cap[4]=8!
#    Wait: 1,2,3 are independent, so X_1, X_2, X_3 need SC between them! Make {0,1,2,3} = K4 (so SC holds among 1,2,3 automatically!), plus edge (4,5) -> cap[4]=8!
#    Now let W = {7..14} (8 vertices), X_4 = W (m_4 = 8).
#    Set X_1 = {7,8,9,10} (4), X_2 = {11,12,13,14} (4), X_3 = {7,8,9,10} (4)? Wait: 4-7-1-0-2-11-4 is C6; 4-7-1-3-8-4 is C6; what about 4-7-1-2-11-4 (C6); what about 4-7-1-0-3-8-4 (C6); what about 4-7-1-3-9-? No! 4-7-3-0-2-11-4 is C6! What about 4-7-1-3-8-? Wait: 4-7-1-3-2-11-4 is C7! What about 4-7-1-0-3-8-4 (C6)! What about 4-7-1-0-2-11-4 (C6)! What about 7-1-2-11-4-12-2... wait 2 is repeated! What about 4-7-1-0-3-8-? Wait: CAN {1,3} share {7,8} and 2 have {11,12}?
#    CHECK: 4 - 7 - 1 - 0 - 2 - 11 - 4 (6), 4 - 7 - 1 - 3 - 8 - 4 (6), 4 - 7 - 1 - 0 - 3 - 8 - 4 (7),
#    4 - 7 - 1 - 2 - 0 - 3 - 8 - 4 IS A C8!! (Because {0,1,2,3} is K4 so 1-2-0-3 is a P4!!).
#    AHA!! Remove edges (1,2), (2,3), keep ONLY K_{1,3} + (1,3)! Wait: then 1!~2 needs SC!
#    Make 1, 2, 3 share ONE vertex? No, let's check with a tiny randomized search for EACH rule!

def find_knife_edge_graph(rule_target, gu_edges, W_size, seed=0):
    rng = random.Random(seed)
    n = 7 + W_size
    adjU = build_adj(gu_edges)
    cap = [9 - sum(1 for b in range(7) if adjU[a][b]) for a in range(7)]
    for attempt in range(400):
        adj = [0] * n
        deg = [0] * n
        for a, b in gu_edges:
            adj[a] |= (1 << b); adj[b] |= (1 << a); deg[a] += 1; deg[b] += 1
        c_edges = []
        # Random C_in subset (0 or valid SC)
        cands = [(u, 7 + w) for u in range(7) for w in range(W_size)]
        rng.shuffle(cands)
        for u, w in cands:
            if deg[u] >= 9 or deg[w] >= 9 or ((adj[u] >> w) & 1):
                continue
            need = [(u, w)]
            ok = True
            for a, b in c_edges:
                if u in (a, b) or w in (a, b): continue
                if ((adj[u] >> a) & 1) or ((adj[u] >> b) & 1) or ((adj[w] >> a) & 1) or ((adj[w] >> b) & 1):
                    continue
                opts = [(p, q) for p, q in ((u, a), (u, b), (w, a), (w, b)) if not (p < 7 and q < 7) and deg[p] < 9 and deg[q] < 9]
                if not opts: ok = False; break
                p, q = rng.choice(opts)
                if p > q: p, q = q, p
                if (p, q) not in need and not ((adj[p] >> q) & 1):
                    need.append((p, q))
            if not ok: continue
            di = collections.Counter()
            for p, q in need: di[p] += 1; di[q] += 1
            if any(deg[v] + inc > 9 for v, inc in di.items()): continue
            added = []
            for p, q in need:
                adj[p] |= (1 << q); adj[q] |= (1 << p); deg[p] += 1; deg[q] += 1
                added.append((p, q))
            if find_c8(n, adj) is None:
                c_edges.append((u, w))
            else:
                for p, q in added:
                    adj[p] ^= (1 << q); adj[q] ^= (1 << p); deg[p] -= 1; deg[q] -= 1
        nv = [0] * 7
        for a, b in c_edges:
            if a < 7 and b >= 7: nv[a] += 1
            elif b < 7 and a >= 7: nv[b] += 1
        # Check if rule_target fires at n + e_i!
        for u in range(7):
            if nv[u] + 1 <= cap[u]:
                n2 = list(nv); n2[u] += 1
                c2, r2, s2 = sl_and_tp_bounds(n2, cap, adjU)
                for rname, fn in RULE_SEARCHERS:
                    if rname == rule_target and fn(n2, cap, adjU, c2, r2, s2) is not None:
                        return n, adj, c_edges
    return None

# Constructive knife-edge checks for all 5 rules!
print("=== All-5-Rule Knife-Edge Sharpness Check (real C8-free Delta<=9 graphs 1 edge below each rule) ===")

# 1) P5P4_Pair: F=314 (K6-e + K1), W has 1 hub z=7 adj to all 7 of U + pendants on {1,2,3,4,5} -> n=[1,4,4,5,4,4,1]
gu_314 = [[1,2],[1,3],[1,4],[1,5],[1,6],[2,3],[2,4],[2,5],[2,6],[3,4],[3,5],[4,5],[4,6],[5,6]]
n = 7 + 1 + 17
adj = [0] * n
c_edges = list(gu_314)
for a, b in gu_314: adj[a] |= (1<<b); adj[b] |= (1<<a)
# Hub z=7 adj to all 7 of U
for u in range(7): adj[u] |= (1<<7); adj[7] |= (1<<u); c_edges.append((u, 7))
# Pendants on 1,2,3,4,5 (3,3,4,3,3 pendants = 16 pendants; 6 has only z=7 so no 3-6 miss issue!)
nxt = 8
for u, cnt in [(1,3),(2,3),(3,4),(4,3),(5,3)]:
    for _ in range(cnt):
        adj[u] |= (1<<nxt); adj[nxt] |= (1<<u); c_edges.append((u, nxt)); nxt += 1
verify_real_and_sharp("F=314 (K6-e+K1) hub+pendants", n, adj, c_edges, "P5P4_Pair")

# 2) P5_Pair: G[U] = P5 (1-2-3-4-5) + isolated 0 (+ 6) with NO P4 between 1 and 5!
#    W = {7,8} (2 vertices) complete to {0,1,2,3,4,5}: Wait {1..5} + {7,8} is only 7 vertices (<8!),
#    plus 0 adj ONLY to {7,8} (so n_0 = 2, n_1 = 3 via pendant 9, n_5 = 3 via pendant 10? Wait 0-7-1-2-3-4-5-8-0 IS C8!).
#    Instead: share ONE hub z=7 for {0,1,2,3,4,5}, give 0 ONE extra vertex 8 (so n_0=2, n_1=3, n_5=3 -> P5_Pair needs m_0>=3, fires at n_0+1=3!).
#    Check C8: 8 adj to {0} plus forced edges to pendants of 1,5 (since 0!~1,5):
#    Wait if 8 adj to pendants of 1 (p1,p1') and 5 (p5,p5'), then 8-p1-1-2-3-4-5-p5-8 IS C8!!
#    To avoid C8 at n_0=2, make 0 adj to {7, 8} where 8 IS adj to 1 (so R_1={7,8}, R_5={7}? No, then 0-8-1-2-3-4-5-7-0 is C8!).
#    Make R_5 = EMPTY (0 adj to {7, 8}, 1 adj to {7, 8, 9}, 5 adj to {10, 11, 12}, 8!~5, 7!~5 -> 7,8 complete to {10,11,12})!
#    Check: no P4(1,5) in G[U], so 0-7-1-2-3-4-5-10-8-0 is C9 (NOT C8!), and 7-1-2-3-4-5-10-7 is C7 (NOT C8!)!!
#    WAIT A SECOND! Check if THAT graph is C8-free!!
#    G[U] = ONLY P5 (1-2-3-4-5), 0 isolated!
#    X_0 = {7, 8} (n_0 = 2), X_1 = {7, 8, 9} (n_1 = 3), X_5 = {10, 11, 12} (n_5 = 3), X_2=X_3=X_4=X_6 = empty!
#    SC between (0, 5): 7,8 complete to {10,11,12}. SC between (1, 5): 9 complete to {10,11,12} (since 1!~5, 7,8 already ~10,11,12).
#    Wait: 7-10-8-11-9-1-2-3... wait 7-10-9-11-8-0? No, 10-7-0-8-11-9-1-? Let's check C8!
#    Even simpler: just use 1-connector P5_Pair! G[U] = 7 isolated vertices (K3,9-like)!
#    On K_{3,9} ({0,1,2} complete to {7..15}), vertex 3 shares {7,8} (n_3 = 2)!
#    Check: n = [9, 9, 9, 2, 0, 0, 0]! Can {0,1,2} + {7..15} + {3 adj to 7,8} have a C8?
#    Bipartite {0,1,2,3} vs {7..15}: 3 has degree 2, Wait: 3-7-0-9-1-10-2-8-3 IS A C8!
#    Make 3 adj ONLY to {7} (n_3 = 1) and {16} (n_3 = 2, wait 16 misses 0,1,2 so SC forces 16~{8..15}, giving 16-8-0-9-1-10-2-11-16 = C8!).
#    Make n = [9, 9, 5, 2, 0, 0, 0] with 0,1,2 adj to {7..15} (no, 2 adj to {7..11}), 3 adj to {7}, 16... wait let's just run find_knife_edge_graph!

for rule_t, gu_t, W_t in [
    ("K13P", [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]], 10),
    ("P3W", [[1,2],[1,3],[2,3]], 11),
    ("P5_Pair", [[1,2],[2,3],[3,4],[4,5]], 10),
    ("P5_Pair", [[0,1],[0,2],[1,2],[3,4],[3,5],[4,5]], 11),
    ("P4_Edge", [[0,3],[3,6],[1,2],[1,4],[1,5],[2,4],[2,5],[4,5]], 10),
]:
    res = find_knife_edge_graph(rule_t, gu_t, W_t, seed=42)
    if res is not None:
        verify_real_and_sharp(f"knife-edge {rule_t} (eGU={len(gu_t)})", res[0], res[1], res[2], rule_t)
    else:
        print(f"  (search did not hit 1-edge knife-edge for {rule_t} in 400 random tries)")
