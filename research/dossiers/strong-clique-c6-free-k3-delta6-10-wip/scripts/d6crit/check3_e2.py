import sys, itertools
sys.dont_write_bytecode = True

def has_c6_with_01(S_size, n0_set, n1_set, O_nbrs):
    """
    Build graph on vertices:
    0, 1 (edge 0-1),
    S = {2, ..., 2+S_size-1} with 0 adj to n0_set, 1 adj to n1_set,
    O = {2+S_size, ..., 2+S_size+len(O_nbrs)-1} with o_i adj to O_nbrs[i] (subset of S).
    Check if ANY C6 exists in this graph (no S-S or O-O edges).
    """
    n = 2 + S_size + len(O_nbrs)
    adj = [set() for _ in range(n)]
    adj[0].add(1); adj[1].add(0)
    for s in n0_set:
        adj[0].add(2 + s); adj[2 + s].add(0)
    for s in n1_set:
        adj[1].add(2 + s); adj[2 + s].add(1)
    for i, nb in enumerate(O_nbrs):
        ov = 2 + S_size + i
        for s in nb:
            adj[ov].add(2 + s); adj[2 + s].add(ov)
    adj_l = [sorted(a) for a in adj]
    for v0 in range(n):
        for v1 in adj_l[v0]:
            if v1 <= v0: continue
            for v2 in adj_l[v1]:
                if v2 <= v0 or v2 == v1: continue
                for v3 in adj_l[v2]:
                    if v3 <= v0 or v3 == v1 or v3 == v2: continue
                    for v4 in adj_l[v3]:
                        if v4 <= v0 or v4 == v1 or v4 == v2 or v4 == v3: continue
                        for v5 in adj_l[v4]:
                            if v5 <= v1 or v5 == v2 or v5 == v3 or v5 == v4: continue
                            if v0 in adj[v5]:
                                return (v0, v1, v2, v3, v4, v5)
    return None

def max_O_bipartite(D, r0, k11, k10, k01, dmin):
    S = r0 - 2
    n0 = set(range(0, k11 + k10))
    n1 = set(range(0, k11)) | set(range(k11 + k10, S))
    # First check what subsets of S of size >= dmin can even appear (single vertex o can't create C6? Wait: check!)
    cands = []
    for sz in range(dmin, min(D, S) + 1):
        for comb in itertools.combinations(range(S), sz):
            if not has_c6_with_01(S, n0, n1, [comb]):
                cands.append(frozenset(comb))
    # Check pairwise compatibility (including self-twins!)
    # Two sets A, B are pair-compatible if [A, B] has no C6
    # Wait: simplify by checking symmetry / clique of compatible sets (or exact DFS up to size 5)
    # Also remember max degree of s in O is <= D - 1 (or D - 2 if s in S11)!
    cap = [D - 2 if s < k11 else D - 1 for s in range(S)]
    compat = {i: set() for i in range(len(cands))}
    for i in range(len(cands)):
        for j in range(i, len(cands)):
            if not has_c6_with_01(S, n0, n1, [cands[i], cands[j]]):
                compat[i].add(j)
                compat[j].add(i)

    best_k = 0
    best_ex = None
    # DFS to find if size 3 (or 2 at r0=12) exists!
    # We only need to check up to size 6
    def dfs(chosen, deg_used, start_idx):
        nonlocal best_k, best_ex
        if len(chosen) > best_k:
            best_k = len(chosen)
            best_ex = [sorted(cands[i]) for i in chosen]
        if len(chosen) >= 5:
            return
        for nxt in range(start_idx, len(cands)):
            if all(nxt in compat[c] for c in chosen):
                # check degree caps
                ok = True
                for s in cands[nxt]:
                    if deg_used[s] + 1 > cap[s]:
                        ok = False; break
                if not ok: continue
                new_chosen = chosen + [nxt]
                if len(new_chosen) >= 3:
                    if has_c6_with_01(S, n0, n1, [cands[i] for i in new_chosen]):
                        continue
                for s in cands[nxt]: deg_used[s] += 1
                dfs(new_chosen, deg_used, nxt)
                for s in cands[nxt]: deg_used[s] -= 1
                if best_k >= 5: return

    dfs([], [0]*S, 0)
    return len(cands), best_k, best_ex

print("=== Testing bipartite S-O C6-freeness (assuming E(O)=empty, deg_S(o)>=r0-D) at D=6 ===")
for r0 in (12, 11, 10, 9):
    dmin = r0 - 6
    profs = []
    for k11 in range(r0 - 1):
        for k10 in range(r0 - 1 - k11):
            k01 = (r0 - 2) - k11 - k10
            if k11 + k10 <= 5 and k11 + k01 <= 5 and k10 >= k01:
                profs.append((k11, k10, k01))
    print(f"\nr0={r0} (dmin={dmin}, |S|={r0-2}):")
    for p in profs:
        nc, bk, bex = max_O_bipartite(6, r0, *p, dmin)
        print(f"  prof={p}: valid_single_O={nc}, max_|O|={bk}, example={bex}")
