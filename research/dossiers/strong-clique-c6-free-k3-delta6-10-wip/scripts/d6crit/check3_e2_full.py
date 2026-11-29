import sys, itertools
sys.dont_write_bytecode = True

def has_c6(n, adj):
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

def check_r9_full(k11, k10, k01):
    """
    Exact check at D=6, r0=9 (d_min=3, defect<=3, E(O) is a matching by (e1)).
    Every isolated o has deg_S(o) >= 3.
    Every matched pair (o1, o2) has deg_S(o1)>=2, deg_S(o2)>=2, and by Lemma E1 + defect<=3:
    N(o1) u N(o2) subset S10 (or S01), and cannot have N(o1) == N(o2) of size 2 (since defect >= 3+1=4>3).
    """
    S = 7
    n0 = set(range(0, k11 + k10))
    n1 = set(range(0, k11)) | set(range(k11 + k10, S))
    s10 = set(range(k11, k11 + k10))
    s01 = set(range(k11 + k10, S))

    def build_adj(iso_list, match_list):
        nO = len(iso_list) + 2 * len(match_list)
        n = 2 + S + nO
        adj = [set() for _ in range(n)]
        adj[0].add(1); adj[1].add(0)
        for s in n0: adj[0].add(2+s); adj[2+s].add(0)
        for s in n1: adj[1].add(2+s); adj[2+s].add(1)
        idx = 2 + S
        for nb in iso_list:
            for s in nb: adj[idx].add(2+s); adj[2+s].add(idx)
            idx += 1
        for nb1, nb2 in match_list:
            o1, o2 = idx, idx + 1
            adj[o1].add(o2); adj[o2].add(o1)
            for s in nb1: adj[o1].add(2+s); adj[2+s].add(o1)
            for s in nb2: adj[o2].add(2+s); adj[2+s].add(o2)
            idx += 2
        return n, adj

    # Valid isolated vertices (deg_S >= 3)
    iso_cands = []
    for sz in range(3, 7):
        for comb in itertools.combinations(range(S), sz):
            n, adj = build_adj([comb], [])
            if not has_c6(n, adj):
                iso_cands.append(frozenset(comb))

    # Valid matched pairs (nb1, nb2), nb1 <= nb2 lex, deg_S >= 2 each, no C6, and NOT (|nb1|=2 and nb1==nb2)
    # Wait: even check general defect! For s1 in nb1 n nb2, if deg(o1)=|nb1|+1, slack=6-(|nb1|+1)=5-|nb1|.
    # Defect on clique edge s1-o1 has >= (5-|nb1|) + 1 (from o2 in N(s1) n N(o1)) <= 3 -> |nb1| >= 3!
    # Wait: what if o1's clique edge s1-o1 is NOT in nb1 n nb2? Then we only reject if ALL s in nb1 are in nb2 and |nb1|=2 (i.e. nb1 subset nb2 and |nb1|=2).
    match_cands = []
    sub2 = []
    for side in (s10, s01):
        side_l = sorted(side)
        for sz in range(2, min(5, len(side_l)) + 1):
            for comb in itertools.combinations(side_l, sz):
                sub2.append(frozenset(comb))
    sub2 = sorted(set(sub2), key=lambda x: (len(x), sorted(x)))
    for i in range(len(sub2)):
        for j in range(i, len(sub2)):
            a, b = sub2[i], sub2[j]
            if not (a <= s10 and b <= s10) and not (a <= s01 and b <= s01):
                continue
            if len(a) == 2 and a <= b:
                continue # every s in a has o2 as common neighbor with o1, slack(o1)=3 -> defect>=4>3
            if len(b) == 2 and b <= a:
                continue
            n, adj = build_adj([], [(a, b)])
            if not has_c6(n, adj):
                match_cands.append((a, b))

    # Check max number of matched pairs alone
    max_m = 0
    best_m = None
    cap = [4 if s < k11 else 5 for s in range(S)]
    def dfs_m(chosen, deg_used, start):
        nonlocal max_m, best_m
        if len(chosen) > max_m:
            max_m = len(chosen); best_m = [match_cands[i] for i in chosen]
        if len(chosen) >= 4: return
        for nxt in range(start, len(match_cands)):
            a, b = match_cands[nxt]
            ok = True
            for s in a:
                if deg_used[s] + 1 > cap[s]: ok = False; break
            if not ok: continue
            for s in a: deg_used[s] += 1
            for s in b:
                if deg_used[s] + 1 > cap[s]: ok = False; break
            if not ok:
                for s in a: deg_used[s] -= 1
                continue
            for s in b: deg_used[s] += 1
            n, adj = build_adj([], [match_cands[i] for i in chosen] + [(a, b)])
            if not has_c6(n, adj):
                dfs_m(chosen + [nxt], deg_used, nxt)
            for s in a: deg_used[s] -= 1
            for s in b: deg_used[s] -= 1
    dfs_m([], [0]*S, 0)

    # Now check max |O| = |iso| + 2*|match| combining BOTH!
    best_O = 0
    best_cfg = None
    # Enumerate all valid match_sets (there will be very few!)
    valid_msets = []
    def collect_m(chosen, deg_used, start):
        valid_msets.append(([match_cands[i] for i in chosen], list(deg_used)))
        if len(chosen) >= 3: return
        for nxt in range(start, len(match_cands)):
            a, b = match_cands[nxt]
            du = list(deg_used)
            ok = True
            for s in a:
                du[s] += 1
                if du[s] > cap[s]: ok = False
            for s in b:
                du[s] += 1
                if du[s] > cap[s]: ok = False
            if not ok: continue
            n, adj = build_adj([], [match_cands[i] for i in chosen] + [(a, b)])
            if not has_c6(n, adj):
                collect_m(chosen + [nxt], du, nxt)
    collect_m([], [0]*S, 0)

    # Precompute iso pairwise compatibility
    iso_compat = {i: set() for i in range(len(iso_cands))}
    for i in range(len(iso_cands)):
        for j in range(i, len(iso_cands)):
            n, adj = build_adj([iso_cands[i], iso_cands[j]], [])
            if not has_c6(n, adj):
                iso_compat[i].add(j); iso_compat[j].add(i)

    for mset, du0 in valid_msets:
        # filter iso_cands compatible with mset
        good_iso = []
        for idx, nb in enumerate(iso_cands):
            if any(du0[s] + 1 > cap[s] for s in nb): continue
            n, adj = build_adj([nb], mset)
            if not has_c6(n, adj):
                good_iso.append(idx)
        def dfs_iso(chosen, du, pos):
            nonlocal best_O, best_cfg
            tot = 2 * len(mset) + len(chosen)
            if tot > best_O:
                best_O = tot
                best_cfg = ([sorted(iso_cands[i]) for i in chosen], [(sorted(a), sorted(b)) for a, b in mset])
            if tot >= 8: return
            for p in range(pos, len(good_iso)):
                nxt = good_iso[p]
                if not all(nxt in iso_compat[c] for c in chosen): continue
                nb = iso_cands[nxt]
                if any(du[s] + 1 > cap[s] for s in nb): continue
                for s in nb: du[s] += 1
                n, adj = build_adj([iso_cands[i] for i in chosen] + [nb], mset)
                if not has_c6(n, adj):
                    dfs_iso(chosen + [nxt], du, p)
                for s in nb: du[s] -= 1
        dfs_iso([], list(du0), 0)
    print(f"r0=9 prof=({k11},{k10},{k01}): iso_cands={len(iso_cands)}, match_cands={len(match_cands)}, max_match_edges={max_m}, MAX_|O|={best_O}, cfg={best_cfg}")

for prof in [(0,4,3),(0,5,2),(1,3,3),(1,4,2),(2,3,2),(3,2,2)]:
    check_r9_full(*prof)
