"""Independent small arithmetic controls for the projective-plane proof."""
from itertools import product, combinations
from functools import lru_cache
from math import isqrt

for q in (2, 3, 5, 7, 11):
    # Canonical nonzero vector representatives: first nonzero entry is 1.
    reps = [(1, a, b) for a,b in product(range(q), repeat=2)]
    reps += [(0, 1, a) for a in range(q)] + [(0, 0, 1)]
    v = q*q+q+1
    assert len(reps) == v
    rows = [sum(1<<j for j,y in enumerate(reps)
                if sum(xi*yi for xi,yi in zip(x,y)) % q == 0)
            for x in reps]
    assert all(x.bit_count()==q+1 for x in rows)
    assert all((x&y).bit_count()==1 for x,y in combinations(rows,2))
    # Symmetric matrix by dot product: line-side properties follow exactly.
    assert all(bool(rows[i]>>j&1)==bool(rows[j]>>i&1)
               for i in range(v) for j in range(v))
    B = isqrt(q*(q+1)**2)-q
    print(f"q={q} v={v} pair_checks={v*(v-1)//2} half_cap={B} total_cap={4*B+2}")
    if q <= 3:
        @lru_cache(None)
        def best(covered):
            return max((1+best(covered|r) for r in rows if r&~covered), default=0)
        ell=best(0)
        assert ell<=2*B+1
        print(f"  exact_one_side={ell} exact_total={2*ell} DP_states={best.cache_info().currsize}")
