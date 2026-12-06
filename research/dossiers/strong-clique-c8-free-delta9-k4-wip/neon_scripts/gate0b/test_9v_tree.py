# Neon gate-0B work, not a proof; native review pending
"""Test the NO-QH 9v e>=19 base tree (and 8v e>=16 comparison), with and without dense7 pruning,
and verify 100% completeness against genc8d7 (all 397 9v graphs, incl. the 2 disconnected ones)."""

import itertools
import time
import networkx as nx
from explore import run_genc8d7

# Precompute all 7-subsets of 9 vertices (C(9,7) = 36) as vertex masks and pair masks
def make_tree_runner(N, emin, order_mode="lex", use_dense7=False):
    pairs = []
    if order_mode == "lex":
        for a in range(N):
            for b in range(a + 1, N):
                pairs.append((a, b))
    else:
        for b in range(1, N):
            for a in range(b):
                pairs.append((a, b))
    P = len(pairs)
    pid = [[-1] * N for _ in range(N)]
    inc = [0] * N
    for i, (a, b) in enumerate(pairs):
        pid[a][b] = pid[b][a] = i
        inc[a] |= 1 << i
        inc[b] |= 1 << i
    full_p = (1 << P) - 1

    # 7-subset pair masks for dense7 check (only if N >= 7)
    sub7_pmasks = []
    if use_dense7 and N >= 7:
        for comb in itertools.combinations(range(N), 7):
            cs = set(comb)
            pm = 0
            for i, (a, b) in enumerate(pairs):
                if a in cs and b in cs:
                    pm |= 1 << i
            sub7_pmasks.append((comb, pm))

    def has_p7(adj, src, dst):
        st = [(src, 1 << src, 1)]
        while st:
            x, mk, d = st.pop()
            if d == 7:
                if (adj[x] >> dst) & 1:
                    return True
                continue
            rem = adj[x] & ~mk
            while rem:
                lsb = rem & -rem
                y = lsb.bit_length() - 1
                rem ^= lsb
                if y != dst:
                    st.append((y, mk | lsb, d + 1))
        return False

    t0 = time.time()
    stats = {"roots": 0, "nodes": 0, "leaves": 0, "sum": 0, "deg": 0, "dense7": 0, "surv": 0, "forb": 0}
    survs = []
    tot_w = 0.0
    tot_mods = 0

    for d0 in range(1, N):
        for k1 in range(0, d0):
            for k2 in range(0, (N - 1) - d0 + 1):
                if 1 + k1 + k2 > d0:
                    continue
                stats["roots"] += 1
                A = 0; F = 0
                for v in range(1, d0 + 1): A |= 1 << pid[0][v]
                for v in range(d0 + 1, N): F |= 1 << pid[0][v]
                for v in range(2, 2 + k1): A |= 1 << pid[1][v]
                for v in range(2 + k1, d0 + 1): F |= 1 << pid[1][v]
                for v in range(d0 + 1, d0 + k2 + 1): A |= 1 << pid[1][v]
                for v in range(d0 + k2 + 1, N): F |= 1 << pid[1][v]
                ge = []
                for v in range(1, N): ge.append((0, v))
                for v in range(2, d0 + 1): ge.append((1, v))
                cstarts = [2, 2 + k1, d0 + 1, d0 + k2 + 1]
                cends = [2 + k1, d0 + 1, d0 + k2 + 1, N]
                for c in range(4):
                    for v in range(cstarts[c], cends[c] - 1):
                        ge.append((v, v + 1))

                def dfs(A, F):
                    stats["nodes"] += 1
                    dlo = [(A & inc[v]).bit_count() for v in range(N)]
                    dhi = [(N - 1) - (F & inc[v]).bit_count() for v in range(N)]
                    ch = True
                    while ch:
                        ch = False
                        for u, v in ge:
                            if dhi[v] > dhi[u]: dhi[v] = dhi[u]; ch = True
                            if dlo[u] < dlo[v]: dlo[u] = dlo[v]; ch = True
                    for v in range(N):
                        if dlo[v] > dhi[v]:
                            stats["leaves"] += 1; stats["deg"] += 1
                            return (1.0, 1, None)
                    if sum(dhi) < 2 * emin:
                        stats["leaves"] += 1; stats["sum"] += 1
                        return (1.0, 1, None)
                    # Check dense7 early (up-closed in A!)
                    if use_dense7 and A.bit_count() >= 18:
                        for comb, pm in sub7_pmasks:
                            if (A & pm).bit_count() >= 18:
                                stats["leaves"] += 1; stats["dense7"] += 1
                                return (1.0, 1, None)
                    adj = [0] * N
                    tmp = A
                    while tmp:
                        lsb = tmp & -tmp; p = lsb.bit_length() - 1; tmp ^= lsb
                        a, b = pairs[p]; adj[a] |= 1 << b; adj[b] |= 1 << a
                    undec = full_p ^ (A | F)
                    nforb = 0
                    tmp = undec
                    while tmp:
                        lsb = tmp & -tmp; p = lsb.bit_length() - 1; tmp ^= lsb
                        a, b = pairs[p]
                        if has_p7(adj, a, b):
                            F |= lsb; nforb += 1
                    stats["forb"] += nforb
                    fw = 0.1 * nforb
                    if nforb:
                        for v in range(N):
                            dh = (N - 1) - (F & inc[v]).bit_count()
                            if dh < dhi[v]: dhi[v] = dh
                        ch = True
                        while ch:
                            ch = False
                            for u, v in ge:
                                if dhi[v] > dhi[u]: dhi[v] = dhi[u]; ch = True
                                if dlo[u] < dlo[v]: dlo[u] = dlo[v]; ch = True
                        for v in range(N):
                            if dlo[v] > dhi[v]:
                                stats["leaves"] += 1; stats["deg"] += 1
                                return (fw + 1.0, 1, None)
                        if sum(dhi) < 2 * emin:
                            stats["leaves"] += 1; stats["sum"] += 1
                            return (fw + 1.0, 1, None)
                    undec = full_p ^ (A | F)
                    if undec == 0:
                        stats["leaves"] += 1; stats["surv"] += 1
                        survs.append(tuple(adj))
                        return (fw + 1.0, 1, None)
                    lsb = undec & -undec
                    w1, l1, c1 = dfs(A | lsb, F)
                    w2, l2, c2 = dfs(A, F | lsb)
                    return (fw + w1 + w2, l1 + l2, (c1, c2, w1, l1, w2, l2))

                w, l, tree = dfs(A, F)
                tot_w += w
                def count_cuts(w, l, node, is_root=False):
                    if (not is_root) and w <= 400.0 and l <= 100:
                        return 1
                    if node is None:
                        return 1
                    c1, c2, w1, l1, w2, l2 = node
                    return count_cuts(w1, l1, c1, False) + count_cuts(w2, l2, c2, False)
                if w <= 400.0 and l <= 100:
                    tot_mods += 1
                else:
                    nc = count_cuts(w, l, tree, True)
                    tot_mods += nc + (nc + 89) // 90
    return stats, tot_w, tot_mods, survs, time.time() - t0

for name, N, emin, om, ud7 in [
    ("9v e>=19 lex  NO-dense7 (critique baseline)", 9, 19, "lex", False),
    ("9v e>=19 lex  WITH-dense7",                   9, 19, "lex", True),
    ("9v e>=19 colex WITH-dense7",                  9, 19, "colex", True),
    ("8v e>=16 lex  WITH-dense7",                   8, 16, "lex", True),
]:
    st, tw, tm, sv, dt = make_tree_runner(N, emin, om, ud7)
    print(f"{name:44s}: nodes={st['nodes']:6d} leaves={st['leaves']:6d} (deg={st['deg']}, sum={st['sum']}, d7={st['dense7']}, surv={st['surv']}) forb={st['forb']} mods={tm:4d} ({dt:.2f}s)", flush=True)
    if name.startswith("9v e>=19 lex  WITH-dense7"):
        survs_9_d7 = sv

# Verify that survs_9_d7 reaches ALL 397 genc8d7 9v e>=19 graphs!
print("\n=== Cross-check 9v WITH-dense7 labelled survivors against genc8d7 9 19:30 (397 graphs) ===", flush=True)
g9_oracle = run_genc8d7(9, 19, 30, connected=False)
# Group oracle by (e, sorted deg seq)
from collections import defaultdict
oracle_by_sig = defaultdict(list)
for idx, g in enumerate(g9_oracle):
    sig = (g.number_of_edges(), tuple(sorted(d for _, d in g.degree())))
    oracle_by_sig[sig].append((idx, g))

matched_oracle = set()
unmatched_surv = 0
for adj in survs_9_d7:
    G = nx.Graph(); G.add_nodes_from(range(9))
    for i in range(9):
        for j in range(i + 1, 9):
            if (adj[i] >> j) & 1:
                G.add_edge(i, j)
    sig = (G.number_of_edges(), tuple(sorted(d for _, d in G.degree())))
    hit = None
    for idx, og in oracle_by_sig[sig]:
        if nx.is_isomorphic(G, og):
            hit = idx
            break
    if hit is not None:
        matched_oracle.add(hit)
    else:
        unmatched_surv += 1

print(f"  Labelled survivors: {len(survs_9_d7)} -> matched {len(matched_oracle)}/{len(g9_oracle)} oracle graphs, unmatched_surv={unmatched_surv}")
