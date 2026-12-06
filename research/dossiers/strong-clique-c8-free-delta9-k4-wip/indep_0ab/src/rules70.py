# INDEP0AB rules70.py -- second, independent Python implementation of the five (7,0) rules, written from the
# GATE0A.md prose, *constructive*: given a concrete instance (G, U, X) it either reports that a rule's abstract
# hypotheses (evaluated on a bound vector m <= n) fire, and then executes the paper proof step by step on the
# concrete sets, returning an explicit 8-cycle, or raises ProofGap if any proof step fails.
import itertools

class ProofGap(Exception):
    pass

CASES = {}
def case(k):
    CASES[k] = CASES.get(k, 0) + 1

def cval(m, adjU, x, y):
    if x == y or adjU[x][y]:
        return 0
    return max(0, min(m[x], m[y]) - 2)

def rval(m, adjU, cap, x, y):
    best = cval(m, adjU, x, y)
    for v in range(7):
        if v in (x, y) or adjU[v][x] or adjU[v][y]:
            continue
        best = max(best, cval(m, adjU, v, x) + cval(m, adjU, v, y) - cap[v])
    return best

def find_path(m, adjU, cap, x, y, L, s, avoid):
    """abstract (U u W)-path x..y with L vertices, avoiding U-set avoid, slack s. returns list of steps
    [(u_next, 'e'|'c', r)] or None."""
    if x == y or x in avoid or y in avoid:
        return None
    res = []
    def dfs(cur, used, nU, steps):
        k = sum(1 for st in steps if st[1] == 'c')
        if nU + k > L:
            return None
        for u in range(7):
            if u in used or u in avoid:
                continue
            opts = []
            if adjU[cur][u]:
                opts.append(('e', 0))
            rr = rval(m, adjU, cap, cur, u)
            if rr >= 1:
                opts.append(('c', rr))
            for typ, rr in opts:
                st2 = steps + [(u, typ, rr)]
                nk = k + (typ == 'c')
                if u == y:
                    if nU + 1 + nk == L:
                        rs = sorted(t[2] for t in st2 if t[1] == 'c')
                        if all(rs[i] >= s + i + 1 for i in range(len(rs))):
                            return st2
                    continue
                r = dfs(u, used | {u}, nU + 1, st2)
                if r:
                    return r
        return None
    return dfs(x, {x}, 1, [])

class Inst:
    def __init__(self, n, adj, X, D):
        self.n = n; self.adj = adj; self.X = X; self.D = D
        self.U = list(range(7)); self.W = set(range(7, n))
        self.NW = [set(w for w in adj[x] if w >= 7) for x in range(7)]
        self.adjU = [[(y in adj[x]) for y in range(7)] for x in range(7)]
        self.cap = [D - sum(1 for y in range(7) if self.adjU[x][y]) for x in range(7)]
        for x in range(7):
            assert len(self.NW[x]) <= self.cap[x]
            assert self.X[x] <= self.NW[x]
    def CN(self, x, y):
        return self.NW[x] & self.NW[y]
    def realise_path(self, x, steps, avoidW):
        """choose connectors greedily in increasing r order avoiding avoidW; returns vertex sequence x..y"""
        conn = [(st[2], i) for i, st in enumerate(steps) if st[1] == 'c']
        chosen = {}
        used = set(avoidW)
        prev = [x] + [st[0] for st in steps]
        for rr, i in sorted(conn):
            a, b = prev[i], steps[i][0]
            cand = sorted(self.CN(a, b) - used)
            if len(self.CN(a, b)) < rr:
                raise ProofGap('connector bound r=%d violated |CN(%d,%d)|=%d' % (rr, a, b, len(self.CN(a, b))))
            if not cand:
                raise ProofGap('slack insufficient')
            chosen[i] = cand[0]; used.add(cand[0])
        seq = [x]
        for i, st in enumerate(steps):
            if i in chosen:
                seq.append(chosen[i])
            seq.append(st[0])
        return seq

def check_c8(inst, cyc):
    if len(cyc) != 8 or len(set(cyc)) != 8:
        raise ProofGap('cycle not 8 distinct vertices: %r' % (cyc,))
    for i in range(8):
        if cyc[(i + 1) % 8] not in inst.adj[cyc[i]]:
            raise ProofGap('missing cycle edge %d-%d in %r' % (cyc[i], cyc[(i + 1) % 8], cyc))
    return True

def pick(S, excl):
    c = sorted(set(S) - set(excl))
    if not c:
        raise ProofGap('empty pick from %r minus %r' % (sorted(S), sorted(excl)))
    return c[0]

def sc_forced(inst, w, a):
    if a not in inst.adj[w]:
        raise ProofGap('strong-clique forced edge %d~%d absent' % (w, a))

# ---- rule enumerations: yield hypotheses tuples (abstract, depends only on m, adjU, cap) ----
def hyp_K13P(m, A, cap):
    for v, u0 in itertools.permutations(range(7), 2):
        for x, y, z in itertools.combinations([t for t in range(7) if t not in (v, u0)], 3):
            if not (A[u0][x] and A[u0][y] and A[u0][z]): continue
            if A[v][x] or A[v][y] or A[v][z]: continue
            cs = [cval(m, A, v, t) for t in (x, y, z)]
            if min(cs) >= 3 and sum(cs) > cap[v]:
                yield (v, u0, x, y, z)

def hyp_P3W(m, A, cap):
    for v in range(7):
        for x, y, z in itertools.combinations([t for t in range(7) if t != v], 3):
            if A[v][x] or A[v][y] or A[v][z]: continue
            r = sorted(cval(m, A, v, t) for t in (x, y, z))
            if r[0] >= 3 and r[1] >= 4 and sum(r) >= cap[v] + 3 and r[0] + r[2] > cap[v]:
                yield (v, x, y, z)

def hyp_P5(m, A, cap):
    for v in range(7):
        for x, y in itertools.combinations([t for t in range(7) if t != v], 2):
            if A[v][x] or A[v][y]: continue
            if min(m[v], m[x], m[y]) < 3: continue
            p = find_path(m, A, cap, x, y, 5, 3, {v})
            if p: yield (v, x, y, p)

def hyp_P5P4(m, A, cap):
    for v in range(7):
        for x, y in itertools.combinations([t for t in range(7) if t != v], 2):
            if A[v][x] or A[v][y]: continue
            if m[v] < 2 or min(m[x], m[y]) < 2 or max(m[x], m[y]) < 3: continue
            p5 = find_path(m, A, cap, x, y, 5, 3, {v})
            if not p5: continue
            p4 = find_path(m, A, cap, x, y, 4, 3, {v})
            if p4: yield (v, x, y, p5, p4)

def hyp_P4E(m, A, cap):
    for v1, v2, a1, a2 in itertools.permutations(range(7), 4):
        if not A[v1][v2] or not A[a1][a2] or A[v1][a1] or A[v2][a2]: continue
        q = [m[v1], m[v2], m[a1], m[a2]]
        if min(q) < 3 or max(q) < 4: continue
        p = find_path(m, A, cap, a1, a2, 4, 2, {v1, v2})
        if p: yield (v1, v2, a1, a2, p)

def reverse_steps(x, steps):
    seq = [x] + [st[0] for st in steps]
    rs = []
    for i in range(len(steps) - 1, -1, -1):
        rs.append((seq[i], steps[i][1], steps[i][2]))
    return seq[-1], rs

# ---- constructive proofs ----
def prove_K13P(I, m, h):
    v, u0, x, y, z = h
    R = {t: I.CN(v, t) for t in (x, y, z)}
    for t in (x, y, z):
        if len(R[t]) < cval(m, I.adjU, v, t): raise ProofGap('SL violated')
    coll = None
    for p, q in ((y, z), (x, z), (x, y)):
        if R[p] & R[q]: coll = (p, q); break
    if coll is None: raise ProofGap('K13P pigeonhole failed')
    p, q = coll; xx = [t for t in (x, y, z) if t not in coll][0]
    c0 = pick(R[p] & R[q], [])
    b = pick(R[q], [c0]); a = pick(R[xx], [b, c0])
    case('K13P'); return [v, a, xx, u0, p, c0, q, b]

def prove_P3W(I, m, h):
    v, x, y, z = h
    S = (x, y, z)
    R = {t: I.CN(v, t) for t in S}
    cv = {t: cval(m, I.adjU, v, t) for t in S}
    for t in S:
        if len(R[t]) < cv[t]: raise ProofGap('SL violated')
    T = R[x] & R[y] & R[z]
    if len(T) >= 2:
        c0, d0 = sorted(T)[:2]; j = x; i, k = y, z; case('P3W.T>=2')
    elif len(T) == 1:
        c0 = next(iter(T)); found = None
        for p, q in itertools.permutations(S, 2):
            P = (R[p] & R[q]) - T
            if P: found = (p, q, pick(P, [])); break
        if not found: raise ProofGap('P3W |T|=1 no P')
        j, k, d0 = found; i = [t for t in S if t not in (j, k)][0]; case('P3W.T=1')
    else:
        j = max(S, key=lambda t: cv[t]); i, k = [t for t in S if t != j]
        A1 = R[i] & R[j]; A2 = R[j] & R[k]
        if not A1 or not A2: raise ProofGap('P3W T=0 pair empty')
        c0 = pick(A1, []); d0 = pick(A2, [c0]); case('P3W.T=0')
    if c0 == d0: raise ProofGap('c0=d0')
    if not (cv[i] >= 3 and cv[k] >= 4):
        i, k = k, i; c0, d0 = d0, c0
    if not (cv[i] >= 3 and cv[k] >= 4): raise ProofGap('P3W orientation')
    a = pick(R[i], [c0, d0]); b = pick(R[k], [a, c0, d0])
    return [v, a, i, c0, j, d0, k, b]

def prove_P5(I, m, h):
    v, x, y, p = h
    Rx, Ry = I.CN(v, x), I.CN(v, y)
    if not Rx or not Ry: raise ProofGap('SL nonempty failed')
    for a in sorted(Rx):
        for b in sorted(Ry):
            if a != b:
                seq = I.realise_path(x, p, {a, b}); case('P5.alpha')
                return [v, a] + seq + [b]
    if not (Rx == Ry and len(Rx) == 1): raise ProofGap('P5 beta shape')
    case('P5.beta')
    zz = next(iter(Rx))
    w = pick(I.X[v], [zz]); a = pick(I.X[x], [zz]); b = pick(I.X[y], [zz, a])
    sc_forced(I, w, a); sc_forced(I, w, b)
    seq = I.realise_path(x, p, {w, a, b})
    return [w, a] + seq + [b]

def prove_P5P4(I, m, h):
    v, x, y, p5, p4 = h
    Rx, Ry = I.CN(v, x), I.CN(v, y)
    for a in sorted(Rx):
        for b in sorted(Ry):
            if a != b:
                seq = I.realise_path(x, p5, {a, b}); case('P5P4.alpha')
                return [v, a] + seq + [b]
    U_ = Rx | Ry
    if len(U_) <= 1:
        zz = next(iter(U_)) if U_ else None
        case('P5P4.beta' + ('0' if not U_ else '1'))
        xx, yy, pp = x, y, p5
        if m[yy] < 3:
            yy0, pp = reverse_steps(x, p5); xx, yy = y, x
        excl = [zz] if zz is not None else []
        w = pick(I.X[v], excl); a = pick(I.X[xx], excl); b = pick(I.X[yy], excl + [a])
        sc_forced(I, w, a); sc_forced(I, w, b)
        seq = I.realise_path(xx, pp, {w, a, b})
        return [w, a] + seq + [b]
    # gamma
    case('P5P4.gamma')
    if Rx and Ry: raise ProofGap('P5P4 gamma shape')
    if Rx:  # swap so that R_x empty: new x = y, new y = x; need P4 from new y (= x) to new x (= y) = p4 itself
        xx, yy = y, x
        p4y = p4
    else:
        xx, yy = x, y
        _, p4y = reverse_steps(x, p4)  # path from y to x
    Ryy = I.CN(v, yy)
    if len(Ryy) < 2: raise ProofGap('gamma |R_y|<2')
    b = pick(Ryy, []); w = pick(I.X[v], [b]); a = pick(I.X[xx], [])
    if a in (b, w): raise ProofGap('gamma a collides')
    sc_forced(I, w, a)
    seq = I.realise_path(yy, p4y, {b, w, a})
    return [v, b] + seq + [a, w]

def prove_P4E(I, m, h):
    v1, v2, a1, a2, p = h
    R1, R2 = I.CN(v1, a1), I.CN(v2, a2)
    if not R1 or not R2: raise ProofGap('SL nonempty failed')
    for pp in sorted(R1):
        for q in sorted(R2):
            if pp != q:
                seq = I.realise_path(a1, p, {pp, q}); case('P4E.alpha')
                return [v1, pp] + seq + [q, v2]
    if not (R1 == R2 and len(R1) == 1): raise ProofGap('P4E beta shape')
    zz = next(iter(R1)); case('P4E.beta')
    # symmetry: images of (v1,v2,a1,a2)
    for (V1, V2, A1, A2) in ((v1, v2, a1, a2), (v2, v1, a2, a1), (a1, a2, v1, v2), (a2, a1, v2, v1)):
        if m[A2] >= 4: break
    else:
        raise ProofGap('P4E no orientation')
    w1 = pick(I.X[V1], [zz]); w2 = pick(I.X[V2], [zz, w1])
    p1 = pick(I.X[A1], [zz, w2]); p2 = pick(I.X[A2], [zz, w1, p1])
    if p1 == w1 or p2 == w2: raise ProofGap('P4E beta collision')
    sc_forced(I, w1, p1); sc_forced(I, w2, p2)
    return [V1, w1, p1, A1, A2, p2, w2, V2]

RULES = [('K13P', hyp_K13P, prove_K13P), ('P3W', hyp_P3W, prove_P3W), ('P5_Pair', hyp_P5, prove_P5),
         ('P5P4_Pair', hyp_P5P4, prove_P5P4), ('P4_Edge', hyp_P4E, prove_P4E)]

def fires(m, A, cap):
    out = []
    for name, hyp, _ in RULES:
        for h in hyp(m, A, cap):
            out.append(name); break
    return out
