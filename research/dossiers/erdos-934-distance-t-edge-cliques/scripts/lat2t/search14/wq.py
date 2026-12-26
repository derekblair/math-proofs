import itertools, numpy as np
def Wq(q):
    def norm(v):
        for x in v:
            if x % q:
                inv = pow(x, q-2, q); return tuple((inv*y) % q for y in v)
    pts = sorted({norm(v) for v in itertools.product(range(q), repeat=4) if any(v)}); idx = {p: i for i, p in enumerate(pts)}
    form = lambda x, y: (x[0]*y[2] - x[2]*y[0] + x[1]*y[3] - x[3]*y[1]) % q
    lines = set()
    for i, x in enumerate(pts):
        for y in pts[i+1:]:
            if form(x, y) == 0:
                L = frozenset(idx[norm(tuple((a*xx + b*yy) % q for xx, yy in zip(x, y)))] for a in range(q) for b in range(q) if (a, b) != (0, 0))
                lines.add(L)
    lines = sorted(lines, key=sorted); n = len(pts)
    E = [(p, n + j) for j, L in enumerate(lines) for p in L]
    return n + len(lines), E
