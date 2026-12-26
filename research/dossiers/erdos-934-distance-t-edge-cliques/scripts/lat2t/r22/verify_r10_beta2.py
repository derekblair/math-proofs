#!/usr/bin/env python3
"""
Standalone exact rational verification script for Task R10:
6-regular H = G of girth >= 6, t = 4, Delta = 6 (delta in {6, 9, 12}, |E| in {1305, 1302, 1299}).

All arithmetic is exact Python Fraction / integer arithmetic; square roots are rigorously
bracketed via integer isqrt at scale 10^6 (sqrt_lo <= sqrt(x) <= sqrt_hi).

Audits performed:
  [1] Exact girth-6 row-identity split D = M + eps and u_i-frame P/Q bounds on a girth-6
      8-lift of PG(2, 5) (900 ordered-pair checks) + non-bipartite girth-6 check (lateral N3 edges).
  [2] Exact verification of c_{5/8}(k,m,w) >= 0, R_4(v) = empty for delta <= 14, and KST
      no-C_4 lemma 2*(L_kst(a, 4a - v) - a) + v >= 0 for all 1 <= a <= 13, 0 <= v <= 4a.
  [3] Exhaustive girth-6 profile enumeration and Per-Vertex Minkowski + Global C_6 / X_ov /
      Moon-Moser charging + Exact 2-vs-4 & 1-vs-5 B*-balance contrast verification for:
        - k = 2 (delta = 6,  |E| = 1305, n = 435)
        - k = 3 (delta = 9,  |E| = 1302, n = 434)
        - k = 4 (delta = 12, |E| = 1299, n = 433)
"""
from fractions import Fraction as F
from math import isqrt
from collections import Counter, deque
import itertools, random, sys, time

SC = 10**6
Y = [F(0), F(1, 10), F(1, 4), F(1, 2), F(3, 4), F(9, 10), F(1)]
PAIRS = list(itertools.combinations(range(6), 2))
GM = [[F(6, 5) if len(set(Q) & set(R)) == 2 else (F(-3, 10) if len(set(Q) & set(R)) == 1 else F(1, 5))
       for R in PAIRS] for Q in PAIRS]

def sqrt_lo(x):
    """Exact rational <= sqrt(x)."""
    x = F(x)
    if x <= 0:
        return F(0)
    r = isqrt(x.numerator * SC * SC // x.denominator)
    assert r * r * x.denominator <= x.numerator * SC * SC
    return F(r, SC)

def sqrt_hi(x):
    """Exact rational >= sqrt(x)."""
    x = F(x)
    if x <= 0:
        return F(0)
    num = x.numerator * SC * SC
    den = x.denominator
    q = (num + den - 1) // den
    r = isqrt(q)
    if r * r < q:
        r += 1
    assert r * r * den >= num
    return F(r, SC)

def c58(k, m, w):
    """Exact N_4 vertex cost in S_4^(5/8)(v)."""
    return F(w, 2) + F(5, 8) * (w - m) - Y[k] * (6 - m)

def p0_vec(f):
    """Exact 15-vector P_0(off(f f^T)) indexed by PAIRS."""
    d = [F(f[i] * f[j]) for i, j in PAIRS]
    R = [F(0)] * 6
    for idx, (i, j) in enumerate(PAIRS):
        R[i] += d[idx]; R[j] += d[idx]
    S = sum(R) / 2
    return [d[idx] - (R[i] + R[j]) / 4 + S / 10 for idx, (i, j) in enumerate(PAIRS)]

def vec_norm2(v):
    """Exact Frobenius norm squared of symmetric zero-diagonal matrix represented by 15-vector v."""
    return 2 * sum(x * x for x in v)

E01 = p0_vec((1, 1, 0, 0, 0, 0))
E1234 = p0_vec((1, 1, 1, 1, 0, 0))
assert E01 == p0_vec((0, 0, 1, 1, 1, 1))
assert E1234 == p0_vec((0, 0, 0, 0, 1, 1))
assert vec_norm2(E01) == F(6, 5)

# =============================================================================
# [1] Row-identity split audit on girth-6 graphs
# =============================================================================
def audit_row_identity():
    def pg_inc(q=5):
        pts = [(a, b, 1) for a in range(q) for b in range(q)] + [(a, 1, 0) for a in range(q)] + [(1, 0, 0)]
        E = [(i, len(pts) + j) for i, p in enumerate(pts) for j, l in enumerate(pts)
             if (p[0] * l[0] + p[1] * l[1] + p[2] * l[2]) % q == 0]
        return 2 * len(pts), E

    def lift(n, E, L, rng):
        adj = [set() for _ in range(n * L)]
        for a, b in E:
            perm = list(range(L)); rng.shuffle(perm)
            for t in range(L):
                adj[a * L + t].add(b * L + perm[t])
                adj[b * L + perm[t]].add(a * L + t)
        return adj

    def bfs(adj, s, cut=6):
        d = {s: 0}; w = {s: 1}; q = deque([s])
        while q:
            a = q.popleft()
            if d[a] >= cut: continue
            for b in adj[a]:
                if b not in d: d[b] = d[a] + 1; w[b] = w[a]; q.append(b)
                elif d[b] == d[a] + 1: w[b] += w[a]
        return d, w

    def girth_ge6(adj):
        for s in range(len(adj)):
            d = {s: 0}; par = {s: -1}; q = deque([s])
            while q:
                a = q.popleft()
                if d[a] >= 3: continue
                for b in adj[a]:
                    if b not in d: d[b] = d[a] + 1; par[b] = a; q.append(b)
                    elif par[a] != b and d[a] + d[b] + 1 < 6: return False
        return True

    rng = random.Random(7)
    n0, E0 = pg_inc(5)
    adj = lift(n0, E0, 8, rng)
    assert all(len(a) == 6 for a in adj) and girth_ge6(adj)
    checks = bad = c6roots = 0
    for v in rng.sample(range(len(adj)), 30):
        dv, wv = bfs(adj, v)
        U = sorted(adj[v]); br = {u: i for i, u in enumerate(U)}
        N2 = [y for y in dv if dv[y] == 2]
        N3 = [z for z in dv if dv[z] == 3]
        N4 = [x for x in dv if dv[x] == 4]
        bry = {y: [br[u] for u in adj[y] if u in br][0] for y in N2}
        if any(sum(1 for y in adj[z] if dv.get(y) == 2) >= 2 for z in N3):
            c6roots += 1
        fr = {u: bfs(adj, u) for u in U}
        def f(x, i):
            return sum(1 for z in adj[x] if dv.get(z) == 3 for y in adj[z] if dv.get(y) == 2 and bry[y] == i)
        for i in range(6):
            di, wi = fr[U[i]]
            rowMpos = rowMneg = 0
            for j in range(6):
                if i == j: continue
                a = sum(f(x, i) * f(x, j) for x in N4)
                Mij = eps1 = eps2 = eps3 = 0
                for z in N3:
                    rj = sum(1 for y in adj[z] if dv.get(y) == 2 and bry[y] == j)
                    if rj == 0: continue
                    if di.get(z) == 4:
                        par = sum(wi[y] for y in adj[z] if dv.get(y) == 2)
                        Mij += rj * (wi[z] - par - 2)
                        lat = sum(wi[t] for t in adj[z] if dv.get(t) == 3 and di.get(t) == 3)
                        lat_loc = sum(1 for t in adj[z] if dv.get(t) == 3
                                      for b in adj[t] if dv.get(b) == 3
                                      and any(dv.get(y) == 2 and bry[y] == i for y in adj[b]))
                        if lat != lat_loc: bad += 1
                        eps1 -= rj * lat
                    elif di.get(z) == 3:
                        ci = sum(f(x, i) for x in adj[z] if dv.get(x) == 4)
                        eps2 += rj * (ci - 2)
                    elif di.get(z) == 2:
                        ci = sum(f(x, i) for x in adj[z] if dv.get(x) == 4)
                        eps3 += rj * (ci - 2)
                    else:
                        bad += 1
                if a - 50 != Mij + eps1 + eps2 + eps3: bad += 1
                if Mij > 0: rowMpos += Mij
                else: rowMneg += -Mij
                checks += 1
            P_ex = Q_ex = 0
            for z in N3:
                if di.get(z) == 4:
                    fz_v = sum(1 for y in adj[z] if dv.get(y) == 2 and bry[y] != i)
                    par = sum(wi[y] for y in adj[z] if dv.get(y) == 2)
                    val = wi[z] - par - 2
                    if val > 0: P_ex += fz_v * val
                    else: Q_ex += fz_v * (-val)
            if rowMpos > P_ex or rowMneg > Q_ex: bad += 1
    assert bad == 0, f"Row identity audit failed: {bad} mismatches"
    print(f"[1] Row-identity split audit: {checks}/{checks} exact checks, 0 mismatches (roots with C6: {c6roots}/30)")

# =============================================================================
# [2] Local vertex costs, R4 = empty, and KST no-C4 lemma
# =============================================================================
def min_ch(n, e):
    if n <= 0: return 10**9 if e > 0 else 0
    q, r = divmod(e, n)
    return (n - r) * q * (q - 1) // 2 + r * (q + 1) * q // 2

_KST_CACHE = {}
def L_kst(a, e):
    if e <= 0: return 0
    key = (a, e)
    if key in _KST_CACHE: return _KST_CACHE[key]
    ca = a * (a - 1) // 2
    ma = min_ch(a, e)
    b = 1
    while b * a < e or b * (b - 1) // 2 < ma or min_ch(b, e) > ca:
        b += 1
    _KST_CACHE[key] = b
    return b

def audit_local_lemmas():
    # (a) Nonnegativity and zero-cost classification of c58(k, m, w)
    zeros = []
    for k in range(1, 7):
        for m in range(1, 7):
            for w in range(max(k, m), 3 * m + 1):
                c = c58(k, m, w)
                assert c >= 0
                if c == 0: zeros.append((k, m, w))
    assert zeros == [(1, 1, 1), (2, 2, 2), (3, 3, 3)]
    # (b) R4(v) = empty for delta <= 14: any k=6, m<=5, w>=6, w<=3m has c58 >= 3/2
    min_k6 = min(c58(6, m, w) for m in range(2, 6) for w in range(6, 3 * m + 1))
    assert min_k6 == F(3, 2)
    assert 6 * min_k6 + 9 == 18 > 14  # L3 >= 9 (since 4*cp2+6*cp3 >= 6) + S4 >= 9 -> >= 18 > 14
    # (c) KST U_diff lemma: 2*(L_kst(a, 4a - v) - a) + v >= 0 for all 1 <= a <= 13, 0 <= v <= 4a
    kst_checks = 0
    for a in range(1, 14):
        for v in range(0, 4 * a + 1):
            assert 2 * (L_kst(a, 4 * a - v) - a) + v >= 0
            kst_checks += 1
    print(f"[2] Local lemmas audit: c58 zeros={zeros}, min c58(k=6,m<=5)={min_k6} (R4=empty), KST lemma {kst_checks}/{kst_checks} PASS")

# =============================================================================
# [3] Type statistics, profile enumeration, and Stage 1 / Stage 2E verification
# =============================================================================
def valid_f_partitions(k, w, fmax):
    res = []
    def rec(rem_k, rem_w, hi, cur):
        if rem_k == 0:
            if rem_w == 0: res.append(tuple(cur))
            return
        if rem_w < rem_k or rem_w > rem_k * hi: return
        for val in range(min(hi, rem_w - (rem_k - 1)), 0, -1):
            rec(rem_k - 1, rem_w - val, val, cur + [val])
    rec(k, w, fmax, [])
    return res

_TS_CACHE = {}
def get_ts(k, m, w, fmax, wm_mode):
    key = (k, m, w, fmax, wm_mode)
    if key in _TS_CACHE: return _TS_CACHE[key]
    parts = valid_f_partitions(k, w, fmax)
    assert parts
    max_n2 = max(vec_norm2(p0_vec(p + (0,) * (6 - k))) for p in parts)
    e_norm_hi = sqrt_hi(max_n2) if (k, w) != (3, 3) else F(0)
    pmax = psum = qmax = qsum = pq_sum = sp_diff = 0
    for fp in parts:
        f6 = fp + (0,) * (6 - k)
        if wm_mode == 0:
            deltas = [(0, 0, 0, 0, 0, 0)]
        elif wm_mode == 1:
            deltas = [tuple(1 if i in (a, b) else 0 for i in range(6))
                      for a in range(k) for b in range(a + 1, k)]
        elif wm_mode == 2:
            pairs = [(a, b) for a in range(k) for b in range(a + 1, k)]
            deltas = list({tuple((1 if i in p1 else 0) + (1 if i in p2 else 0) for i in range(6))
                           for p1 in pairs for p2 in pairs})
        elif wm_mode == 3:
            deltas = [tuple(2 if i in (a, b, c) else 0 for i in range(6))
                      for a in range(k) for b in range(a + 1, k) for c in range(b + 1, k)]
        for d6 in deltas:
            if any(f6[v] > 0 and f6[v] + d6[v] > w for v in range(6)): continue
            pv = []; qv = []; dv_diff = []
            for v in range(6):
                fv = f6[v]
                if fv == 0:
                    pv.append(0); qv.append(0); dv_diff.append(0)
                else:
                    val = w - (fv + d6[v]) - 2
                    if val >= 0:
                        pv.append(fv * val); qv.append(0); dv_diff.append(fv * (val - 1))
                    else:
                        pv.append(0); qv.append(fv * (-val)); dv_diff.append(fv * (-val - 1))
            pmax = max(pmax, max(pv)); psum = max(psum, sum(pv))
            qmax = max(qmax, max(qv)); qsum = max(qsum, sum(qv))
            pq_sum = max(pq_sum, sum(pv) + sum(qv))
            sp_diff = max(sp_diff, max(dv_diff) - min(dv_diff))
    res = dict(e_norm_hi=e_norm_hi, pmax=pmax, psum=psum, qmax=qmax, qsum=qsum, pq_sum=pq_sum, sp_diff=sp_diff)
    _TS_CACHE[key] = res
    return res

_EXTRA_NORM_CACHE = {}
def extra_norm_hi(kk, ww, fmax):
    key = (kk, ww, fmax)
    if key in _EXTRA_NORM_CACHE: return _EXTRA_NORM_CACHE[key]
    if (kk, ww) in ((3, 3), (2, 2), (4, 4)):
        res = F(0)
    else:
        parts = valid_f_partitions(kk, ww, fmax)
        max_n2 = F(0)
        for fp in parts:
            v = p0_vec(fp + (0,) * (6 - kk))
            if kk == 2: v = [v[t] - E01[t] for t in range(15)]
            elif kk == 4: v = [v[t] - E1234[t] for t in range(15)]
            n2 = vec_norm2(v)
            if n2 > max_n2: max_n2 = n2
        res = sqrt_hi(max_n2)
    _EXTRA_NORM_CACHE[key] = res
    return res

def enumerate_n3_configs(delta):
    out = []
    for cp3 in (0, 1):
        for cp2 in (0, 1, 2):
            if cp3 == 1 and cp2 > 0: continue
            for e in range(0, delta // 2 + 1):
                if cp3 == 1 and e > 0: continue
                lam2_max = 0 if cp2 == 0 else (min(e, 4) if cp2 == 1 else min(2 * e, 8))
                for lam2 in range(0, lam2_max + 1):
                    L3 = F(9, 2) * cp2 + F(45, 4) * cp3 + 2 * e + F(9, 8) * lam2
                    if L3 <= delta:
                        out.append((cp2, cp3, e, lam2, L3))
    return out

def enumerate_profiles(k_param):
    delta = 3 * k_param
    fmax = 2 if delta <= 9 else 3
    Cmax = 1 if delta <= 6 else 2
    max_Xov = 6 * Cmax
    all_profiles = []
    for (cp2, cp3, e, lam2, L3) in enumerate_n3_configs(delta):
        C3 = cp2 + 2 * cp3
        Srem = delta - L3
        if cp2 == 0 and cp3 == 0: wm_patterns = [(0, 0, 0)]
        elif cp2 == 1 and cp3 == 0: wm_patterns = [(4 - lam2, 0, 0)]
        elif cp2 == 2 and cp3 == 0:
            assert lam2 == 0
            wm_patterns = [(8, 0, 0), (6, 1, 0)]
        elif cp3 == 1 and cp2 == 0:
            assert lam2 == 0
            wm_patterns = [(0, 0, 3)]
        else:
            raise AssertionError()

        types0 = [(kk, mm, mm, 0, c58(kk, mm, mm))
                  for kk in range(1, 7) for mm in range(kk, min(6, kk * fmax) + 1)
                  if (kk, mm) not in ((1, 1), (2, 2), (3, 3)) and mm - kk <= max_Xov and c58(kk, mm, mm) <= Srem]
        types1 = [(kk, mm, mm + 1, 1, c58(kk, mm, mm + 1))
                  for kk in range(2, 7) for mm in range(1, 7)
                  if kk <= mm + 1 <= kk * fmax and mm + 1 - kk <= max_Xov and c58(kk, mm, mm + 1) <= Srem]
        types2 = [(kk, mm, mm + 2, 2, c58(kk, mm, mm + 2))
                  for kk in range(2, 7) for mm in range(1, 7)
                  if kk <= mm + 2 <= kk * fmax and mm + 2 - kk <= max_Xov and c58(kk, mm, mm + 2) <= Srem]
        types3 = [(kk, mm, mm + 2, 3, c58(kk, mm, mm + 2))
                  for kk in range(3, 7) for mm in range(1, 7)
                  if kk <= mm + 2 <= kk * fmax and mm + 2 - kk <= max_Xov and c58(kk, mm, mm + 2) <= Srem]

        def gen_exact(tlist, cnt, idx, rem_b, rem_x, cur):
            if cnt == 0: yield (cur, rem_b, rem_x); return
            if idx == len(tlist): return
            kk, mm, ww, md, cc = tlist[idx]; xov = ww - kk
            for c in range(0, cnt + 1):
                if c * cc > rem_b or c * xov > rem_x: break
                nxt = cur + ((tlist[idx], c),) if c > 0 else cur
                yield from gen_exact(tlist, cnt - c, idx + 1, rem_b - c * cc, rem_x - c * xov, nxt)

        def gen_free0(idx, rem_b, rem_x, cur):
            if idx == len(types0): yield (cur, rem_b, max_Xov - rem_x); return
            kk, mm, ww, md, cc = types0[idx]; xov = ww - kk
            c = 0
            while c * cc <= rem_b and c * xov <= rem_x:
                nxt = cur + ((types0[idx], c),) if c > 0 else cur
                yield from gen_free0(idx + 1, rem_b - c * cc, rem_x - c * xov, nxt)
                c += 1

        for (n1_req, n2p2_req, n2p3_req) in wm_patterns:
            for cur1, b1, x1 in gen_exact(types1, n1_req, 0, Srem, max_Xov, ()):
                for cur2, b2, x2 in gen_exact(types2, n2p2_req, 0, b1, x1, cur1):
                    for cur3, b3, x3 in gen_exact(types3, n2p3_req, 0, b2, x2, cur2):
                        for nonfree, rem_sf2, Xov in gen_free0(0, b3, x3, cur3):
                            nf_cnt = nf_m3 = 0; Q = [0] * 7
                            for (kk, mm, ww, md, cc), cnt in nonfree:
                                nf_cnt += cnt; nf_m3 += (mm - 3) * cnt; Q[kk] += (6 - mm) * cnt
                            r12 = nf_m3 - 3 * k_param + 9 * C3 + 2 * e
                            if r12 < 0 or Q[1] > Q[5] + Q[6]: continue
                            max_n111 = min(r12 // 2, (Q[5] + Q[6] - Q[1]) // 5)
                            for n111 in range(0, max_n111 + 1):
                                n222 = r12 - 2 * n111
                                n333 = (250 - k_param + C3) - nf_cnt - n111 - n222
                                if n333 < 0: continue
                                Q1, Q2, Q3, Q4, Q5, Q6 = Q[1] + 5 * n111, Q[2] + 4 * n222, Q[3] + 3 * n333, Q[4], Q[5], Q[6]
                                for e66 in range(0, Q6 // 2 + 1):
                                 if e66 > rem_sf2: break
                                 for e56 in range(0, min(Q5, Q6 - 2 * e66) + 1):
                                  c6a = e66 + F(9, 10) * e56
                                  if c6a > rem_sf2: break
                                  for e46 in range(0, min(Q4, Q6 - 2 * e66 - e56) + 1):
                                   c6b = c6a + F(3, 4) * e46
                                   if c6b > rem_sf2: break
                                   for e36 in range(0, min(Q3, Q6 - 2 * e66 - e56 - e46) + 1):
                                    c6c = c6b + F(1, 2) * e36
                                    if c6c > rem_sf2: break
                                    for e26 in range(0, min(Q2, Q6 - 2 * e66 - e56 - e46 - e36) + 1):
                                     e16 = Q6 - 2 * e66 - e56 - e46 - e36 - e26
                                     if e16 > Q1: continue
                                     c6d = c6c + F(1, 4) * e26 + F(1, 10) * e16
                                     if c6d > rem_sf2: continue
                                     e15 = Q1 - e16; rem5 = Q5 - e15 - e56
                                     if rem5 < 0: continue
                                     for e55 in range(0, rem5 // 2 + 1):
                                      c5a = c6d + F(4, 5) * e55
                                      if c5a > rem_sf2: break
                                      for e45 in range(0, min(Q4 - e46, rem5 - 2 * e55) + 1):
                                       c5b = c5a + F(13, 20) * e45
                                       if c5b > rem_sf2: break
                                       for e35 in range(0, min(Q3 - e36, rem5 - 2 * e55 - e45) + 1):
                                        e25 = rem5 - 2 * e55 - e45 - e35
                                        if e25 > Q2 - e26: continue
                                        c5c = c5b + F(2, 5) * e35 + F(3, 20) * e25
                                        if c5c > rem_sf2: continue
                                        e24 = Q2 - e26 - e25; rem4 = Q4 - e46 - e45 - e24
                                        if rem4 < 0: continue
                                        for e44 in range(0, rem4 // 2 + 1):
                                         e34 = rem4 - 2 * e44
                                         if e34 > Q3 - e36 - e35 or (Q3 - e36 - e35 - e34) % 2 != 0: continue
                                         if c5c + F(1, 2) * e44 + F(1, 4) * e34 != rem_sf2: continue
                                         all_profiles.append(dict(
                                             k=k_param, cp2=cp2, cp3=cp3, e=e, lam2=lam2,
                                             n111=n111, n222=n222, n333=n333, nonfree=nonfree, Xov=Xov,
                                             edges=(e15, e16, e24, e25, e26, e34, e35, e36, e44, e45, e46, e55, e56, e66)
                                         ))
    return all_profiles

def Neps_hi(cp2, cp3, e, lam2, Xov, Cmax):
    if cp3 == 1 or e <= 1: n1 = F(0)
    elif cp2 == 0: n1 = F(e * (e - 1))
    elif cp2 == 1:
        n1 = (F(4) if lam2 == 1 else F(2)) if e == 2 else (F(10) if lam2 == 1 else F(6))
    else: raise AssertionError()
    n2 = sqrt_hi(8 * e * e) if lam2 == 0 else F(4 * lam2) + sqrt_hi(8 * (e - lam2) * (e - lam2))
    if cp2 == 0 and cp3 == 0: n3 = F(0)
    elif cp2 == 1 and cp3 == 0: n3 = sqrt_hi(2 * (2 - lam2) ** 2)
    elif cp2 == 2 and cp3 == 0: n3 = sqrt_hi(32)
    elif cp3 == 1 and cp2 == 0: n3 = sqrt_hi(6)
    else: raise AssertionError()
    C3 = cp2 + 2 * cp3
    if Xov == 0 or (C3 + e == 0): n4 = F(0)
    else:
        q_ex, r_ex = divmod(Xov, Cmax)
        n4 = F(C3 + e + lam2) * sqrt_hi(q_ex * Cmax * Cmax + r_ex * r_ex)
    return n1 + n2 + n3 + n4

def eval_profile(p, fmax, Cmax):
    cp2, cp3, e, lam2 = p['cp2'], p['cp3'], p['e'], p['lam2']
    n111, n222, n333, nonfree, Xov = p['n111'], p['n222'], p['n333'], p['nonfree'], p['Xov']
    (e15, e16, e24, e25, e26, e34, e35, e36, e44, e45, e46, e55, e56, e66) = p['edges']
    C3 = cp2 + 2 * cp3; c6 = cp2 + 3 * cp3
    N_good = n333; R_good = 0; Q3_bad = 0
    Pmax = Psum = 0; Qmax = 2 * n111 + n222; Qsum = 2 * n111 + 2 * n222
    PQsum = 2 * n111 + 2 * n222; sp_extra = n111
    ebad_01_cnt = n222; ebad_other_hi = F(0)
    for (kk, mm, ww, md, cc), cnt in nonfree:
        ts = get_ts(kk, mm, ww, fmax, md)
        Pmax += cnt * ts['pmax']; Psum += cnt * ts['psum']
        Qmax += cnt * ts['qmax']; Qsum += cnt * ts['qsum']
        PQsum += cnt * ts['pq_sum']
        if kk == 3 and ww == 3:
            N_good += cnt; R_good += cnt * (3 - mm)
            sp_extra += cnt * (ts['pmax'] + ts['qmax'])
        else:
            if kk == 3: Q3_bad += cnt * (6 - mm)
            sp_extra += cnt * ts['sp_diff']
            if (kk, ww) in ((2, 2), (4, 4)): ebad_01_cnt += cnt
            else: ebad_other_hi += cnt * ts['e_norm_hi']
    T_max = e34 + e35 + e36 + Q3_bad
    LB0 = 8 * (F(15 * N_good, 2) - F(N_good * N_good, 40) - F(13 * T_max, 2))
    raw = F(Pmax * Psum + Qmax * Qsum)
    D = (T_max + R_good) // 3
    spread = D + C3 + e + sp_extra
    xb = F(PQsum, 6)
    pop = 6 * (xb * xb + F(spread * spread, 4))
    U = min(raw, pop)
    Ebad_hi = sqrt_hi(F(6 * ebad_01_cnt * ebad_01_cnt, 5)) + ebad_other_hi
    Ne = Neps_hi(cp2, cp3, e, lam2, Xov, Cmax)
    return dict(LB0=LB0, U=U, Ebad_hi=Ebad_hi, Ne=Ne, Pmax=Pmax, c6=c6, T_max=T_max, N_good=N_good)

def compute_K6(k_param, profiles, evals):
    Cmax = 1 if 3 * k_param <= 6 else 2
    Pmax_c6 = max((ev['Pmax'] for p, ev in zip(profiles, evals) if ev['c6'] >= 1), default=0)
    worst_x1 = 0
    for p in profiles:
        cp2, cp3, e, lam2, Xov = p['cp2'], p['cp3'], p['e'], p['lam2'], p['Xov']
        if cp2 + cp3 == 0: continue
        C3 = cp2 + 2 * cp3
        loss_26 = 2 * cp2 + 4 * cp3 + 2 * e + lam2
        eps_pos = 2 * e + 2 * cp2 + cp3 + (e + cp2 + cp3) * min(Xov, Cmax)
        worst_x1 = max(worst_x1, C3 + loss_26 + eps_pos)
    return 50 - k_param + Pmax_c6 + 2 * Cmax + worst_x1, Pmax_c6, worst_x1

def compute_Nge4_c6(profiles):
    return max((sum(c for t, c in p['nonfree'] if t[2] >= 4)
                for p in profiles if p['cp2'] + p['cp3'] >= 1), default=0)

def min_X3(p):
    return sum(cnt * max(0, t[2] - 2 * t[0]) for t, cnt in p['nonfree'])

def partitions_int(n):
    if n == 0: yield (); return
    def rec(rem, hi, k_left, cur):
        if rem == 0: yield tuple(cur); return
        if k_left == 0: return
        lo = (rem + k_left - 1) // k_left
        for v in range(min(hi, rem), lo - 1, -1):
            yield from rec(rem - v, v, k_left - 1, cur + [v])
    yield from rec(n, n, 15, [])

assert list(partitions_int(4)) == [(4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)]

_PERMS6 = list(itertools.permutations(range(6)))
_PAIR_IDX = {p: i for i, p in enumerate(PAIRS)}
_PERM_ON_PAIRS = [tuple(_PAIR_IDX[tuple(sorted((perm[i], perm[j])))] for i, j in PAIRS) for perm in _PERMS6]
_CANON_CACHE = {}

def canonical_placements(part):
    if part in _CANON_CACHE: return _CANON_CACHE[part]
    if not part: _CANON_CACHE[part] = [()]; return [()]
    groups = []
    i = 0
    while i < len(part):
        j = i
        while j < len(part) and part[j] == part[i]: j += 1
        groups.append((part[i], j - i)); i = j
    states = {tuple([0] * 15)}
    for val, cnt in groups:
        for _ in range(cnt):
            nxt = set()
            for st in states:
                for q in range(15):
                    if st[q] == 0:
                        lst = list(st); lst[q] = val
                        nxt.add(max(tuple(lst[mp[r]] for r in range(15)) for mp in _PERM_ON_PAIRS))
            states = nxt
    out = []
    for st in sorted(states):
        qs = []; used = set()
        for val in part:
            for q in range(15):
                if st[q] == val and q not in used:
                    qs.append(q); used.add(q); break
        out.append(tuple(qs))
    _CANON_CACHE[part] = out
    return out

def compositions(total, slots):
    if slots == 1: yield (total,); return
    for x in range(total + 1):
        for r in compositions(total - x, slots - 1): yield (x,) + r

def tau_moon_moser(a, m):
    if a <= 2 or 4 * m <= a * a: return 0
    return (m * (4 * m - a * a) + 3 * a - 1) // (3 * a)

def check_balance_strong(z0, slack, D, S_plus, S_minus, cap_minus, z_sum_tot):
    M_hi = z_sum_tot // 6
    M_lo = (z_sum_tot - 6 * D + 5) // 6
    for M in range(M_lo, M_hi + 1):
        need_up = need_dn = max_abs = 0; ok = True
        for zi in z0:
            if zi < M:
                diff = M - zi
                if diff > S_plus + slack: ok = False; break
                need_up += diff
            else:
                if zi > M + D:
                    diff = zi - (M + D)
                    if diff > cap_minus: ok = False; break
                    need_dn += diff
                max_abs += min(cap_minus, zi - M)
        if ok and need_up <= S_plus + 2 * slack and need_dn <= S_minus and S_minus <= max_abs + (S_plus + 2 * slack - need_up):
            return True
    return False

def L_pair(a, v, d4):
    e_lo = max(0, 4 * a - v)
    return max(L_kst(a, e_lo), (e_lo - d4 + 1) // 2)

def stage2_test(p, ev, fmax, Cmax, lhs_base, beta, exact_slack_limit=3):
    cp2, cp3, e, lam2 = p['cp2'], p['cp3'], p['e'], p['lam2']
    n111, n222, n333, nonfree, Xov = p['n111'], p['n222'], p['n333'], p['nonfree'], p['Xov']
    (e15, e16, e24, e25, e26, e34, e35, e36, e44, e45, e46, e55, e56, e66) = p['edges']
    C3 = cp2 + 2 * cp3
    n1_tot = n111; n2_tot = n222; n3_bad = n4_tot = n5_tot = R_good = 0
    Delta2_minus = Delta4_plus = 0; E_extra_hi = F(0)
    for (kk, mm, ww, md, cc), cnt in nonfree:
        if kk == 1: n1_tot += cnt
        elif kk == 2:
            n2_tot += cnt
            if mm > 2: Delta2_minus += cnt * (mm - 2)
        elif kk == 3:
            if ww == 3: R_good += cnt * (3 - mm)
            else: n3_bad += cnt
        elif kk == 4:
            n4_tot += cnt
            if mm < 4: Delta4_plus += cnt * (4 - mm)
        elif kk == 5: n5_tot += cnt
        E_extra_hi += cnt * extra_norm_hi(kk, ww, fmax)

    sqrt_LB = sqrt_lo(ev['LB0']); Ne = ev['Ne']; S = n2_tot + n4_tot
    if S == 0:
        lo = sqrt_LB - E_extra_hi - Ne
        mg = lhs_base - (lo * lo if lo > 0 else F(0))
        return ('killed', mg) if mg < 0 else ('surv', mg)

    assert n2_tot <= 13
    T_ext = e34 + e35 + e36; D = (ev['T_max'] + R_good) // 3
    S_plus = n5_tot; L_sum = 2 * cp2 + 6 * cp3 + 2 * e + lam2
    S_minus = n1_tot + 3 * n3_bad + Xov + L_sum
    cap_minus = n1_tot + n3_bad + min(Xov, Cmax) + min(L_sum, C3 + e)
    V_tot = e25 + e26 + Delta2_minus; W_tot = V_tot + Delta4_plus

    Phi_pos = T_ext + R_good + 3 * n3_bad + 2 * n1_tot + n5_tot + (3 * min(Xov, 2 * Cmax) - Xov) + (3 * min(L_sum, 2 * (C3 + e)) - L_sum)
    Phi_neg = T_ext + R_good + 3 * n3_bad + n1_tot + 2 * n5_tot + Xov + L_sum
    U_diff = (2 * (2 * (n4_tot - n2_tot) + Phi_pos) + 3 * V_tot) // 12
    zpair_max = (2 * (n4_tot - n2_tot) + Phi_pos) // 3
    zpair_min = -((Phi_neg - 2 * (n4_tot - n2_tot)) // 3)

    Psi_pos = T_ext + R_good + 3 * n3_bad + 5 * n1_tot + n5_tot + (6 * min(Xov, Cmax) - Xov) + (6 * min(L_sum, C3 + e) - L_sum)
    Psi_neg = T_ext + R_good + 3 * n3_bad + n1_tot + 5 * n5_tot + Xov + L_sum
    z_max = (2 * (n4_tot - n2_tot) + Psi_pos) // 6
    z_min = -((Psi_neg - 2 * (n4_tot - n2_tot)) // 6)
    if z_min > z_max: return ('infeas', None)
    z_sum_tot = 2 * (n4_tot - n2_tot) + S_plus - S_minus

    def check_z_contrasts(z0, slack):
        need_zmin = 0
        for zi in z0:
            if zi > z_max or zi + slack < z_min: return False
            if zi < z_min: need_zmin += z_min - zi
        if need_zmin > 2 * slack: return False
        for i in range(6):
            for j in range(i + 1, 6):
                sij = z0[i] + z0[j]
                if sij > zpair_max or sij + 2 * slack < zpair_min: return False
        return True

    pareto_tbl = {}
    for a in range(1, n2_tot + 1):
        cap_b = a + U_diff
        if cap_b < 0: pareto_tbl[a] = []; continue
        by_L = {}
        for v in range(0, min(V_tot, 4 * a) + 1):
            for d4 in range(0, Delta4_plus + 1):
                lv = L_pair(a, v, d4)
                if lv > cap_b: continue
                if lv not in by_L: by_L[lv] = [(v, d4)]
                elif not any(pv <= v and pd <= d4 for pv, pd in by_L[lv]):
                    by_L[lv] = [(pv, pd) for pv, pd in by_L[lv] if not (v <= pv and d4 <= pd)] + [(v, d4)]
        triples = []
        for lv in sorted(by_L):
            for v, d4 in by_L[lv]:
                if not any(tl <= lv and tv <= v and td <= d4 for tl, tv, td in triples):
                    triples.append((lv, v, d4))
        pareto_tbl[a] = triples

    worst_mg = None; any_feas = False
    for part in partitions_int(n2_tot):
        m = len(part)
        if (U_diff < 0 and m < 15) or any(not pareto_tbl[a] for a in part): continue
        L_set = set()
        def gen_L(idx, rv, rd, rb, cur):
            if idx == m: L_set.add(tuple(cur)); return
            for lv, vv, dv in pareto_tbl[part[idx]]:
                if vv <= rv and dv <= rd and lv <= rb:
                    gen_L(idx + 1, rv - vv, rd - dv, rb - lv, cur + [lv])
        gen_L(0, V_tot, Delta4_plus, n4_tot, [])
        if not L_set: continue
        L_tuples = []
        for lt in sorted(L_set):
            if not any(all(x <= y for x, y in zip(prev, lt)) for prev in L_tuples):
                L_tuples.append(lt)

        def min_tau_exact(b_occ):
            if beta == 0: return 0
            dp = [0] * (W_tot + 1)
            for t in range(m):
                a = part[t]; bt = b_occ[t]
                if tau_moon_moser(a, 4 * a - bt) == 0: continue
                ndp = [10**9] * (W_tot + 1)
                for used in range(W_tot + 1):
                    bv = dp[used]
                    if bv >= 10**9: continue
                    for wt in range(0, min(W_tot - used, max(0, 4 * a - bt)) + 1):
                        tv = bv + tau_moon_moser(a, 4 * a - wt - bt)
                        if tv < ndp[used + wt]: ndp[used + wt] = tv
                dp = ndp
            return min(dp)

        def min_tau_capped(L_tup, slack):
            if beta == 0: return 0
            R_tot = W_tot + slack
            dp = [0] * (R_tot + 1)
            for t in range(m):
                a = part[t]; Lt = L_tup[t]
                if tau_moon_moser(a, 4 * a - Lt) == 0: continue
                cap_rt = min(W_tot + min(slack, a + U_diff - Lt), max(0, 4 * a - Lt))
                ndp = [10**9] * (R_tot + 1)
                for used in range(R_tot + 1):
                    bv = dp[used]
                    if bv >= 10**9: continue
                    for rt in range(0, min(R_tot - used, cap_rt) + 1):
                        tv = bv + tau_moon_moser(a, 4 * a - Lt - rt)
                        if tv < ndp[used + rt]: ndp[used + rt] = tv
                dp = ndp
            return min(dp)

        for qs in canonical_placements(part):
            A = [0] * 6
            for t, q in enumerate(qs):
                u, v = PAIRS[q]; A[u] += part[t]; A[v] += part[t]
            for L_tup in L_tuples:
                slack = n4_tot - sum(L_tup)
                z0 = [-A[i] for i in range(6)]
                for t, q in enumerate(qs):
                    u, v = PAIRS[q]; z0[u] += L_tup[t]; z0[v] += L_tup[t]
                if not check_z_contrasts(z0, slack): continue
                if not check_balance_strong(z0, slack, D, S_plus, S_minus, cap_minus, z_sum_tot): continue
                if slack <= exact_slack_limit:
                    a_vec = [0] * 15; Lb = [0] * 15
                    for t, q in enumerate(qs): a_vec[q] = part[t]; Lb[q] = L_tup[t]
                    for sv in compositions(slack, 15):
                        b_vec = [Lb[q] + sv[q] for q in range(15)]
                        if any(b_vec[q] - a_vec[q] > U_diff for q in range(15)): continue
                        z_fin = [0] * 6
                        for q in range(15):
                            diff = b_vec[q] - a_vec[q]
                            if diff: u, v = PAIRS[q]; z_fin[u] += diff; z_fin[v] += diff
                        if not check_z_contrasts(z_fin, 0): continue
                        if not check_balance_strong(z_fin, 0, D, S_plus, S_minus, cap_minus, z_sum_tot): continue
                        any_feas = True
                        c_vec = [a_vec[q] + b_vec[q] for q in range(15)]
                        Fv = sum(c_vec[q] * GM[q][r] * c_vec[r] for q in range(15) for r in range(15) if c_vec[q] and c_vec[r])
                        lo = sqrt_LB - (sqrt_hi(Fv) + E_extra_hi) - Ne
                        rhs = lo * lo if lo > 0 else F(0)
                        mg = (lhs_base - beta * min_tau_exact([b_vec[q] for q in qs])) - rhs
                        if worst_mg is None or mg > worst_mg: worst_mg = mg
                else:
                    caps = sorted([2 * part[t] + U_diff for t in range(m)] + [max(0, U_diff)] * (15 - m), reverse=True)
                    if sum(caps) < S: continue
                    rem_S = S; sum_c2 = 0
                    for cap in caps:
                        take = min(rem_S, cap); sum_c2 += take * take; rem_S -= take
                        if rem_S == 0: break
                    if rem_S > 0: continue
                    R_base = [A[i] for i in range(6)]
                    for t, q in enumerate(qs): u, v = PAIRS[q]; R_base[u] += L_tup[t]; R_base[v] += L_tup[t]
                    Rmin = [max(R_base[i], 2 * A[i] + z_min) for i in range(6)]
                    remR = 2 * S - sum(Rmin)
                    if remR < 0: continue
                    any_feas = True
                    while remR > 0:
                        mi = min(range(6), key=lambda i: Rmin[i])
                        Rmin[mi] += 1; remR -= 1
                    gram_hi = max(F(0), min(F(6 * S * S, 5), F(2 * sum_c2) - F(sum(r * r for r in Rmin), 2) + F(S * S, 5)))
                    lo = sqrt_LB - (sqrt_hi(gram_hi) + E_extra_hi) - Ne
                    rhs = lo * lo if lo > 0 else F(0)
                    mg = (lhs_base - beta * min_tau_capped(L_tup, slack)) - rhs
                    if worst_mg is None or mg > worst_mg: worst_mg = mg
    if not any_feas: return ('infeas', None)
    return ('killed', worst_mg) if worst_mg < 0 else ('surv', worst_mg)

def run_k(k_param, a2, a3, beta):
    t0 = time.time()
    delta = 3 * k_param
    fmax = 2 if delta <= 9 else 3
    Cmax = 1 if delta <= 6 else 2
    P = enumerate_profiles(k_param)
    evals = [eval_profile(p, fmax, Cmax) for p in P]
    K6, Pmax_c6, worst_x1 = compute_K6(k_param, P, evals)
    Nge4_c6 = compute_Nge4_c6(P)

    s1 = []; worst_s1_kill = None
    for p, ev in zip(P, evals):
        lo = sqrt_lo(ev['LB0']) - ev['Ebad_hi'] - ev['Ne']
        rhs = lo * lo if lo > 0 else F(0)
        credit = a2 * p['Xov'] + (a3 - 2 * a2) * min_X3(p)
        supply = 4 * a2 * p["cp2"] + 3 * a3 * p["cp3"] + F(2 * Nge4_c6, 6) * beta * ev["c6"]
        lhs = ev['U'] + 4 * K6 * ev['c6'] + supply - credit
        mg = lhs - rhs
        if mg >= 0:
            s1.append((p, ev, lhs))
        else:
            if worst_s1_kill is None or mg > worst_s1_kill:
                worst_s1_kill = mg

    inf = kil = 0; surv = []; worst_s2_kill = None
    for p, ev, lhs in s1:
        st, mg = stage2_test(p, ev, fmax, Cmax, lhs, beta, exact_slack_limit=3)
        if st == 'infeas': inf += 1
        elif st == 'killed':
            kil += 1
            if worst_s2_kill is None or mg > worst_s2_kill: worst_s2_kill = mg
        else:
            surv.append((mg, p, ev, lhs))

    dt = time.time() - t0
    print(f"[3] k={k_param} (delta={delta}, |E|={1311-delta}, n={437-k_param}) [{dt:.2f}s]")
    print(f"    Params: a2={a2}, a3={a3}, beta={beta} | Proved globals: K6={K6} (Pmax_c6={Pmax_c6}, worst_x1={worst_x1}), Nge4_c6={Nge4_c6}")
    print(f"    Profiles={len(P)} -> S1_surv={len(s1)} -> S2(infeas={inf}, killed={kil}, SURVIVORS={len(surv)})")
    if len(surv) == 0:
        wm = worst_s1_kill if worst_s2_kill is None else (worst_s2_kill if worst_s1_kill is None else max(worst_s1_kill, worst_s2_kill))
        print(f"    VERDICT: CLOSED (0 survivors; worst killed margin = {float(wm):.4f})")
    else:
        by_cfg = Counter((p['cp2'], p['cp3'], p['e'], p['lam2'], p['Xov'] > 0) for _, p, *_ in surv)
        print(f"    VERDICT: OPEN ({len(surv)} survivors, ALL Xov>0: {all(p['Xov']>0 for _,p,*_ in surv)})")
        print(f"    Breakdown (cp2,cp3,e,lam2,Xov>0): {dict(sorted(by_cfg.items()))}")
        surv.sort(key=lambda x: x[0], reverse=True)
        print("    Top 15 survivors:")
        for mg, p, ev, lhs in surv[:15]:
            print(f"      mg={float(mg):7.2f} cfg=({p['cp2']},{p['cp3']},{p['e']},{p['lam2']}) Xov={p['Xov']} "
                  f"n2={p['n222']} nf={[(t[:3],c) for t,c in p['nonfree']]} "
                  f"U={float(ev['U']):.1f} LB0={float(ev['LB0']):.1f} Ne={float(ev['Ne']):.2f}")
    return len(surv)

if __name__ == "__main__":
    audit_row_identity()
    audit_local_lemmas()
    s2 = run_k(2, a2=0, a3=0, beta=0)
    s3 = run_k(3, a2=20, a3=40, beta=0)
    s4 = run_k(4, a2=40, a3=240, beta=45)
    assert s2 == 0 and s3 == 0
    print(f"SUMMARY: k=2 survivors={s2} (CLOSED), k=3 survivors={s3} (CLOSED), k=4 survivors={s4}")
