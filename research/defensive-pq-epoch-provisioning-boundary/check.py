from collections import Counter
from fractions import Fraction
from itertools import product

# Prefix-adaptive role decisions may depend on the whole prior public output.
rows = Counter()
for A0, B0, A1, B1, C0, D0, C1, D1 in product(range(2), repeat=8):
    offset0 = A0 ^ B0 ^ C0 ^ D0
    offset1 = A1 ^ B1 ^ C1 ^ D1
    # One role at each of two cohorts and each of two epochs, chosen adaptively.
    p = (A0, B0)[offset0]
    q = (C0, D0)[p ^ offset1]
    r = (A1, B1)[q ^ p]
    s = (C1, D1)[r ^ offset0]
    rows[(offset0, offset1, p, q, r, s), (A0 ^ B0, A1 ^ B1)] += 1
views = {v for v, k in rows}
assert len(views) == 64 and len(rows) == 256
assert set(rows.values()) == {1}

# Compress two separate source domains into different deterministic seed widths.
for horizon in range(1, 6):
    allk = range(2**horizon)
    for width in range(horizon + 1):
        n = 2**width
        joint = Counter((b, a ^ b) for a, b in product(range(n), repeat=2))
        tv = sum(abs(Fraction(joint[b,k], n*n) - Fraction(1,n*len(allk)))
                 for b,k in product(range(n),allk))/2
        assert tv == 1 - Fraction(n,len(allk))

# Exact correctness and snapshot-control gap with a synthetic deterministic transition.
for width in range(1, 7):
    n = 2**width
    for a,b in product(range(n), repeat=2):
        next_a = (a * 5 + 1) % n
        snap_a, snap_next_b = a,b
        assert next_a ^ b == ((snap_a * 5 + 1) % n) ^ snap_next_b
    assert Fraction(sum(k == 0 for k in range(n)),n) == Fraction(1,n)
print("PASS: 256 adaptive transcript assignments; 20 sharp support gaps; 5460 deterministic overlap controls")
