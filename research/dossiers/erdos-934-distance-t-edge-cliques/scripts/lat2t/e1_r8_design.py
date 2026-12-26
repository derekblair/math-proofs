# Escape 1 (Hadamard r x r array) at t=4, r ~ 8: local twin geometry from PG(3,q) (COND_2T3_PACKET sec 5, round 11).
# Twins C(u) = points, pool N_1(C(u)) = lines, adjacency = incidence. Requirements of the array's 2-neighbourhood:
#  every twin has Delta pool neighbours; every twin pair has a common pool neighbour (pairwise distance 2);
#  pool size <= Delta^2; p(v') = |N(v') cap C(u)| ~ Delta/r.  Exact construction + exact checks.
from itertools import product, combinations
from fractions import Fraction as F
def pg3(q):
    def norm(v):
        for c in v:
            if c % q:
                inv = pow(c, q-2, q); return tuple((x*inv) % q for x in v)
    pts = sorted({norm(v) for v in product(range(q), repeat=4) if any(v)}); idx = {p: i for i, p in enumerate(pts)}
    lines = set()
    for a, b in combinations(pts, 2):
        L = frozenset(idx[norm(tuple((s*x + t*y) % q for x, y in zip(a, b)))] for s in range(q) for t in range(q) if (s, t) != (0, 0))
        lines.add(L)
    return pts, sorted(lines, key=sorted)
if __name__ == '__main__':
    viol = 0; out = []
    for q in (2, 3, 5, 7):
        pts, lines = pg3(q); v = len(pts); rep = [0]*v; cov = {}
        for L in lines:
            for p in L: rep[p] += 1
            for e in combinations(sorted(L), 2): cov[e] = cov.get(e, 0) + 1
        D = q*q + q + 1
        viol += (set(rep) != {D}) + (len(cov) != v*(v-1)//2) + (set(cov.values()) != {1}) + (v != (q**4-1)//(q-1)) + (len(lines) != (q*q+1)*D)
        viol += not (len(lines) <= D*D) + (set(len(L) for L in lines) != {q+1})
        r = F(D*D, v); s = sum(len(L)*(len(L)-1)//2 for L in lines)
        viol += (s != v*(v-1)//2)
        out.append(f"PG(3,{q}): Delta={D} |C|=v={v} pool={len(lines)} ({float(F(len(lines), D*D)):.4f} Delta^2) p={q+1} (Delta/r={float(D/r):.3f}) r=Delta^2/v={float(r):.4f}  covering sum C(p,2)={s} = C(v,2) (exact, each pair once)")
    print("\n".join(out)); print("PG(3,q) twin-geometry checks, violations:", viol)
    # necessary-condition table for an exact r=8 linear space with pool = Delta^2 (Neon's parameters): impossible
    bad = [D for D in range(8, 2000, 8) if (D*D//8 - 1) % (D//8 - 1 or 1) == 0 and D//8 > 1 and (D*D//8 - 1)//(D//8 - 1) == D]
    print("Delta with an exact uniform-block linear space at r=8 (v=Delta^2/8, block Delta/8, replication Delta):", bad)
