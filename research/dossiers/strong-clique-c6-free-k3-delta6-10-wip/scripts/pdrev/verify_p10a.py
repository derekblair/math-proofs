import sys, itertools
sys.dont_write_bytecode = True

# Exhaustive independent verification of Lemma P10-A and PROOF_1A Theorem 7.5 at Delta = 10
# Checks ALL 2^10 = 1024 labeled 5-vertex graphs G[U] and ALL feasible e-vectors (e_0..e_4) with sum(e) <= m_G - 1.

edges5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]

def enum_e(k, max_sum):
    if k == 1:
        for x in range(max_sum + 1):
            yield (x,)
        return
    for x in range(max_sum + 1):
        for rest in enum_e(k - 1, max_sum - x):
            yield (x,) + rest

total_tuples = 0
b_empty_tuples = 0
b_nonempty_tuples = 0
max_by_subcase = {}
violations = []
p10a_case2_hits = 0
p10a_case2_tight = 0

for mask in range(1 << 10):
    adj = [set() for _ in range(5)]
    m_GU = 0
    for idx, (u, v) in enumerate(edges5):
        if (mask >> idx) & 1:
            adj[u].add(v)
            adj[v].add(u)
            m_GU += 1
    mG = 10 - m_GU
    if mG == 0:
        continue
    d = [len(adj[i]) for i in range(5)]
    dbar = [4 - d[i] for i in range(5)]
    B = [i for i in range(5) if dbar[i] >= 2]

    # Check exact Lemma 7.4 graph identity for every vertex c in U
    for c in range(5):
        N = [x for x in range(5) if x != c and x not in adj[c]]
        R = [x for x in range(5) if x != c and x in adj[c]]
        e_in = sum(1 for i in range(len(N)) for j in range(i + 1, len(N)) if N[j] not in adj[N[i]])
        e_out = sum(1 for i in range(len(R)) for j in range(i + 1, len(R)) if R[j] not in adj[R[i]])
        lhs = sum(d[x] for x in N) + mG + e_in
        rhs = 4 * len(N) + e_out
        assert lhs == rhs, f"Exact identity failed: {lhs} != {rhs}"

    for e in enum_e(5, mG - 1):
        total_tuples += 1
        if not B:
            b_empty_tuples += 1
            # Verify Lemma 7.2 preconditions
            assert mG <= 2 and sum(e) <= 1
            continue
        b_nonempty_tuples += 1
        f = [d[i] + e[i] for i in range(5)]
        min_ec = min(e[i] for i in B)
        # Test EVERY minimizer c in B and EVERY valid (a, b) tie-breaking pair
        for c in B:
            if e[c] != min_ec:
                continue
            N = [x for x in range(5) if x != c and x not in adj[c]]
            R = [x for x in range(5) if x != c and x in adj[c]]
            e_in = sum(1 for i in range(len(N)) for j in range(i + 1, len(N)) if N[j] not in adj[N[i]])
            # Check strengthened Lemma 7.4 inequality
            r_choose2 = len(R) * (len(R) - 1) // 2
            assert sum(f[x] for x in N) + e[c] + e_in + 1 <= 4 * len(N) + r_choose2

            # Check e_c <= 1 when |B| >= 2
            if len(B) >= 2:
                assert e[c] <= 1, f"e_c > 1 for |B|>=2: {mask}, {e}, {c}"

            # Find all valid (a, b) pairs achieving the two smallest f-values on N
            f_sorted = sorted(f[x] for x in N)
            f0, f1 = f_sorted[0], f_sorted[1]
            for a in N:
                if f[a] != f0:
                    continue
                for b in N:
                    if b == a or f[b] != f1:
                        continue
                    Ma = max(f[c], f[a])
                    Mb = max(f[c], f[b])
                    margin = Ma + Mb - d[c]
                    branch = (
                        "B=1" if len(B) == 1 else "B>=2",
                        f"dbar={len(N)}",
                        "fc<=fa" if f[c] <= f[a] else ("fa<fc<=fb" if f[c] <= f[b] else "fb<fc")
                    )
                    max_by_subcase[branch] = max(max_by_subcase.get(branch, -999), margin)
                    if margin > 7:
                        violations.append((mask, e, c, a, b, margin))
                    # Specifically verify P10-A's middle branch logic
                    if len(B) >= 2 and len(N) == 2 and f[a] < f[c] <= f[b]:
                        assert f[a] + f[b] + e[c] + e_in <= 8
                        if f[a] == 0:
                            p10a_case2_hits += 1
                            assert d[a] == 0 and e[a] == 0
                            assert a in B
                            assert e[c] == 0
                            assert e_in == 1
                            assert f[b] <= 7
                            if margin == 7:
                                p10a_case2_tight += 1
                        else:
                            assert f[b] + e[c] <= 7

print(f"Total labeled (G[U], e) tuples checked: {total_tuples} (B=empty: {b_empty_tuples}, B!=empty: {b_nonempty_tuples})")
print(f"Violations of M_a + M_b <= d_c + 7: {len(violations)}")
print(f"P10-A middle branch Case 2 (f(a)=0) hits: {p10a_case2_hits}, tight (margin=7): {p10a_case2_tight}")
print("Exact max(M_a + M_b - d_c) by subcase:")
for k in sorted(max_by_subcase):
    print(f"  {k}: max = {max_by_subcase[k]}")

# Check Lemma 7.3 arithmetic at Delta = 10 for all valid (d_c, M_a, M_b)
D = 10
for dc in (0, 1, 2):
    for Ma in range(dc, 20):
        for Mb in range(Ma, 20):
            if Ma + Mb <= dc + 7:
                # Lemma 7.3 bounds:
                # |S_c n S_a| >= D - Ma - 1
                # |S_c n S_b| >= D - Mb - 1
                # |S_a n S_b n S_c| >= D + dc - Ma - Mb - 2
                l3 = D + dc - Ma - Mb - 2
                lcb = D - Mb - 1
                lca = D - Ma - 1
                assert l3 >= 1 and lcb >= 2 and lca >= 3, f"Lemma 7.3 fail at {(dc, Ma, Mb)}"
print("Lemma 7.3 check at Delta = 10: ALL PASS")
