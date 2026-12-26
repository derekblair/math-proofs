# Escape 1 (Hadamard r x r array, t=4): exact checks of the twin-class covering condition (COND_2T3_PACKET App. C).
# (a) Neon's array has |C(u)| = n = Delta^2/r twins, pairwise at distance <= 2, all of whose neighbours lie in a pool of
#     Delta^2 vertices with p(v') = |N(v') cap C(u)|.  Every pair must have a common pool neighbour:
#        sum_{v'} C(p(v'),2) >= C(n,2),  sum_{v'} p(v') = n*Delta.
#     With p == Delta/r (uniform, as in the array) the left side is (Delta^4/r^2 - Delta^3/r)/2 < (Delta^4/r^2 - Delta^2/r)/2.
#     Minimum over p with the given sum: Var(p) >= (n/Delta)(1 - 1/Delta)  (= mean(p)(1-1/Delta)).
# (b) Local realisation by a transversal design TD(k,n), n prime: points (g,x), g<k, x in Z_n; blocks {(g, a g + b)},
#     plus the k groups.  Each point lies on n+1 blocks, each pair on exactly one: a linear space with Delta = n+1.
from fractions import Fraction as F
from itertools import combinations
viol = 0; checks = 0
for D in range(4, 200):
    for r in range(2, D + 1):
        if (D*D) % r or D % r: continue
        n = D*D//r; p = D//r; checks += 1
        lhs = D*D*p*(p - 1)//2; rhs = n*(n - 1)//2
        if not lhs < rhs: viol += 1                      # uniform array must FAIL the covering condition
        # variance lower bound: sum p^2 >= n^2 + n(D-1) with sum p = nD over D^2 pool vertices
        var_lb = F(n*n + n*(D - 1), D*D) - F(n, D)**2
        if var_lb != F(n, D)*(1 - F(1, D)): viol += 1
print(f"(a) uniform-array covering failure: {checks} (Delta,r) pairs, violations {viol}")
def td(k, n):
    pts = [(g, x) for g in range(k) for x in range(n)]
    blocks = [frozenset((g, (a*g + b) % n) for g in range(k)) for a in range(n) for b in range(n)] + [frozenset((g, x) for x in range(n)) for g in range(k)]
    return pts, blocks
bad = 0; tot = 0
for n in (5, 7, 11, 13):
    for k in range(2, n + 1):
        pts, blocks = td(k, n); cov = {}
        for B in blocks:
            for e in combinations(sorted(B), 2): cov[e] = cov.get(e, 0) + 1
        rep = {p: 0 for p in pts}
        for B in blocks:
            for p in B: rep[p] += 1
        ok = all(cov.get(e, 0) == 1 for e in combinations(sorted(pts), 2)) and set(rep.values()) == {n + 1}
        tot += 1; bad += (not ok)
        if k in (2, n//2, n):
            D = n + 1; print(f"   TD({k},{n}): v={len(pts)} blocks={len(blocks)} replication={n+1} linear={ok}  -> Delta={D}, r=Delta^2/v={F(D*D, len(pts))}, pool {len(blocks)} vs Delta^2={D*D}")
print(f"(b) TD linear spaces: {tot} built, {bad} failures")
