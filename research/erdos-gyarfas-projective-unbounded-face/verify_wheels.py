"""Exact universal local price certificate; no solver or external data."""
from itertools import product
from collections import Counter
LABEL = (5, 6, 7, 31)  # 31 is a formal wildcard, not the actual degree.
PRICE = ((0, -34, -24, -54),
         (34, 0, 17, -54),
         (24, -17, 0, 22),
         (54, 54, -22, 0))
BAD = (8, 16, 32)
assert all(PRICE[i][j] == -PRICE[j][i] and abs(PRICE[i][j]) <= 164
           for i in range(4) for j in range(4))
def counts(n):
    scores = Counter()
    profiles = set()
    for idx in product(range(4), repeat=n):
        w = tuple(LABEL[i] for i in idx)
        if any(2 + sum(w[(j+s) % n] - 2 for s in range(r)) in BAD
               for j in range(n) for r in range(1,n)):
            continue
        blocks = False
        for mask in range(1 << n):
            t = tuple((mask >> j) & 1 for j in range(n))
            length = n + sum(t[j] * (w[j]-2) - 2*t[j]*t[(j+1)%n]
                             for j in range(n))
            if length in BAD:
                blocks = True
                break
        if blocks:
            continue
        scores[164*(6-n)+sum(PRICE[n-5][j] for j in idx)] += 1
        profiles.add(tuple(idx.count(j) for j in range(4)))
    return sum(scores.values()), len(profiles), max(scores), scores[max(scores)]
expected = ((107,13,-6,6), (527,26,-6,18), (835,29,-6,14))
for n in (5,6,7):
    r = counts(n)
    print(n, *r)
    assert r == expected[n-5]
    assert r[2] < 0
for n in (9, 10, 20, 1000):
    assert 984 - 110*n < 0

# Independent exhaustive endpoint relaxation for the charge budget.
edge_max = []
for a in range(4):
    maxima = []
    for b in range(4):
        candidates = []
        if b == 3:
            candidates.append(PRICE[a][b])  # every degree >= 9 is negative
        else:
            d = LABEL[b]
            for w in product(range(4), repeat=d):
                if a not in w or (b == 0 and 0 in w):
                    continue
                if any(w[j] == w[(j+1)%d] == 0 for j in range(d)):
                    continue
                s = 164*(6-d)+sum(PRICE[b][j] for j in w)
                candidates.append(PRICE[a][b]+max(0,s))
        maxima.append(max(candidates) if candidates else None)
    edge_max.append(max(x for x in maxima if x is not None))
    print('external',LABEL[a],maxima,edge_max[-1])
assert edge_max == [119,136,136,136]
closed = [164*(6-d)+d*b for d,b in zip((5,6,7,9),edge_max)]
triple = [164*(6-d)+(d-2)*b for d,b in zip((5,6,7,9),edge_max)]
assert closed == [759,816,788,732] and max(closed) < 984
assert triple == [521,544,516,460] and max(triple)*3 == 1632
assert 1632//110 == 14
