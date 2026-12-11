# Explicit finite groups as (elements, multiplication table, inverse, identity index). numpy only.
import numpy as np, itertools
def from_elems(elems, mul, key=lambda x: x):
    idx = {key(e): i for i, e in enumerate(elems)}; N = len(elems)
    T = np.empty((N, N), dtype=np.int32)
    for i, a in enumerate(elems):
        for j, b in enumerate(elems):
            T[i, j] = idx[key(mul(a, b))]
    e = int(np.where((T == np.arange(N)[None, :]).all(axis=1))[0][0])
    inv = np.argmax(T == e, axis=1).astype(np.int32)
    return T, inv, e
def psl2(p, proj=True, pgl=False):
    # SL(2,p) / PSL(2,p) / PGL(2,p), p prime
    els = []
    for a, b, c, d in itertools.product(range(p), repeat=4):
        det = (a*d - b*c) % p
        if (pgl and det != 0) or (not pgl and det == 1): els.append((a, b, c, d))
    def mul(x, y):
        a, b, c, d = x; e, f, g, h = y
        return ((a*e+b*g) % p, (a*f+b*h) % p, (c*e+d*g) % p, (c*f+d*h) % p)
    def norm(x):
        if not (proj or pgl): return x
        cands = []
        for l in range(1, p):
            y = tuple((l*v) % p for v in x)
            if pgl or ((y[0]*y[3]-y[1]*y[2]) % p == 1): cands.append(y)
        return min(cands)
    reps = sorted({norm(x) for x in els})
    return from_elems(reps, mul, key=norm)
def gf2_3():
    # GF(8) = F2[x]/(x^3+x+1)
    def m(a, b):
        r = 0
        for i in range(3):
            if (b >> i) & 1: r ^= a << i
        for i in (4, 3):
            if (r >> i) & 1: r ^= 0b1011 << (i-3)
        return r
    return m
def psl2_8():
    m = gf2_3(); els = []
    for a, b, c, d in itertools.product(range(8), repeat=4):
        if m(a, d) ^ m(b, c) == 1: els.append((a, b, c, d))
    def mul(x, y):
        a, b, c, d = x; e, f, g, h = y
        return (m(a, e) ^ m(b, g), m(a, f) ^ m(b, h), m(c, e) ^ m(d, g), m(c, f) ^ m(d, h))
    return from_elems(els, mul)  # SL(2,8)=PSL(2,8), order 504
def semidirect(n, m, k):
    # Z_n x| Z_m, generator of Z_m acts by multiplication by k (k^m = 1 mod n)
    assert pow(k, m, n) == 1 % n
    els = [(a, b) for a in range(n) for b in range(m)]
    def mul(x, y): return ((x[0] + pow(k, x[1], n) * y[0]) % n, (x[1] + y[1]) % m)
    return from_elems(els, mul)
def heis(p):
    els = list(itertools.product(range(p), repeat=3))
    def mul(x, y): return ((x[0]+y[0]) % p, (x[1]+y[1]) % p, (x[2]+y[2]+x[0]*y[1]) % p)
    return from_elems(els, mul)
def sym(n):
    els = list(itertools.permutations(range(n)))
    def mul(x, y): return tuple(x[y[i]] for i in range(n))
    return from_elems(els, mul)
def alt(n):
    def par(p): return sum(1 for i in range(n) for j in range(i+1, n) if p[i] > p[j]) % 2
    els = [p for p in itertools.permutations(range(n)) if par(p) == 0]
    def mul(x, y): return tuple(x[y[i]] for i in range(n))
    return from_elems(els, mul)
def direct(G1, G2):
    T1, i1, e1 = G1; T2, i2, e2 = G2; n1, n2 = len(i1), len(i2)
    T = (T1[:, None, :, None] * n2 + T2[None, :, None, :]).reshape(n1*n2, n1*n2).astype(np.int32)
    inv = (i1[:, None] * n2 + i2[None, :]).reshape(-1).astype(np.int32)
    return T, inv, e1*n2 + e2
def cyclic(n):
    T = ((np.arange(n)[:, None] + np.arange(n)[None, :]) % n).astype(np.int32)
    return T, ((-np.arange(n)) % n).astype(np.int32), 0
