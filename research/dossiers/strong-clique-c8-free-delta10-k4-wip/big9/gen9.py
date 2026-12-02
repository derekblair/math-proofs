#!/usr/bin/env python3
"""Big34_9 certificate generator (native, Neon review pending).
Reads trees.txt (gs9e output), adds the root pattern (inc/exc), computes QH witnesses, replays the Lean checker
K4D10Z.Chk.chk exactly (Python mirror), then (gen9lean.py) partitions into modules."""
import sys, os, pickle
sys.setrecursionlimit(100000)
HERE = os.path.dirname(os.path.abspath(__file__))
N = 9
def has(A, a, b): return (A >> (16 * a + b)) & 1 == 1
def add(A, a, b): return A | (1 << (16 * a + b)) | (1 << (16 * b + a))

def cellOf(d0, k1, k2, i):
    if i == 0: return 0
    if i == 1: return 1
    if i <= 1 + k1: return 2
    if i <= d0: return 3
    if i <= d0 + k2: return 4
    return 5
def geB(d0, k1, k2, i, j):
    return i < 9 and j < 9 and ((i == 0 and j >= 1) or (i < j and cellOf(d0, k1, k2, i) == cellOf(d0, k1, k2, j)) or
                                (i == 1 and 2 <= j and j <= d0))
def inN1(d0, k1, k2, b): return b <= 1 + k1 or (d0 < b and b <= d0 + k2)
def PpB(d0, k1, k2, a, b):
    return (a == 0 and 1 <= b and b <= d0 and b < 9) or (a == 1 and 2 <= b and b < 9 and inN1(d0, k1, k2, b))
def PmB(d0, k1, k2, a, b):
    return (a == 0 and d0 < b and b < 9) or (a == 1 and 2 <= b and b < 9 and not inN1(d0, k1, k2, b))
pairs9 = [(a, b) for a in range(9) for b in range(9)]
def geOf(r): return [p for p in pairs9 if geB(*r, *p)]
def PpOf(r): return [p for p in pairs9 if PpB(*r, *p)]
def PmOf(r): return [p for p in pairs9 if PmB(*r, *p)]

def parse(lines, i):
    l = lines[i].split()
    if l[0] == 'F':
        c = list(map(int, l[1:])); assert len(c) == 8
        t, j = parse(lines, i + 1)
        return ('F', c, t), j
    if l[0] == 'S':
        a, b = int(l[1]), int(l[2])
        t1, j = parse(lines, i + 1)
        t2, j = parse(lines, j)
        return ('S', a, b, t1, t2), j
    if l[0] == 'Lsum': return ('sum', i), i + 1   # i: unique per node (constant tuples would share an id)
    if l[0] == 'Ldeg': return ('deg', int(l[1]), int(l[2])), i + 1
    if l[0] == 'Lqh': return ('qh', int(l[1])), i + 1
    if l[0] == 'Lsurv': return ('surv', tuple(map(int, l[1:]))), i + 1
    raise ValueError(l)

def load():
    lines = open(os.path.join(HERE, 'trees.txt')).read().split('\n')
    roots = []; i = 0
    while i < len(lines) and lines[i]:
        l = lines[i].split(); assert l[0] == 'ROOT'
        r = tuple(map(int, l[1:]))
        t, i = parse(lines, i + 1)
        assert lines[i] == 'END'; i += 1
        pat = [(0, j) for j in range(1, 9)] + [(1, j) for j in range(2, 9)]
        for (a, b) in reversed(pat):
            t = ('inc', a, b, t) if PpB(*r, a, b) else ('exc', a, b, t)
        roots.append((r, t))
    return roots

def nodupB(c): return len(set(c)) == len(c)
def witOK(A, c):
    return len(c) == 8 and nodupB(c) and all(x < 9 for x in c) and all(has(A, c[i + 1], c[(i + 2) % 8]) for i in range(7))
def consec(A, c): return all(has(A, c[i], c[i + 1]) for i in range(len(c) - 1))
def pathOK(A, k, c): return len(c) == k and nodupB(c) and all(x < 9 for x in c) and consec(A, c)
def rel(w, v):
    m = 0
    for c in w:
        if c[0] == v: m |= 1 << c[-1]
        if c[-1] == v: m |= 1 << c[0]
    return m
def masks(w): return [rel(w, v) for v in range(9)]
def popc(S): return bin(S & 511).count('1')
def noself(R): return all(not (R[v] >> v) & 1 for v in range(9))
def freeB(R, S): return all(not (S >> v) & 1 or (R[v] & S) == 0 for v in range(9))
def abound(R, a): return all(not freeB(R, S) or popc(S) <= a for S in range(512))
def indOK(A, v, R): return all(not (R >> w) & 1 or not has(A, v, w) for w in range(9))
def nd(A, R7, R6, k, v, S, T, R):
    if k == 0: return False
    b = 1 << v; r7, r6 = R7[v], R6[v]
    return ((not indOK(A, v, R) or nd(A, R7, R6, k - 1, v + 1, S, T, R | b)) and
            (not ((r7 & S) == 0 and (r6 & T) == 0) or nd(A, R7, R6, k - 1, v + 1, S | b, T, R)) and
            (not ((r7 & T) == 0 and (r6 & S) == 0) or nd(A, R7, R6, k - 1, v + 1, S, T | b, R)) and
            (not ((r7 & S) == 0 and (r6 & T) == 0 and (r7 & T) == 0 and (r6 & S) == 0) or
             nd(A, R7, R6, k - 1, v + 1, S | b, T | b, R)))
def Dn(F, v): return sum(1 for w in range(9) if w != v and not has(F, v, w))
def cntA(A, j): return sum(1 for w in range(9) if has(A, j, w))
def Dp(ge, F, j):
    m = Dn(F, j)
    for p in reversed(ge):
        if p[1] == j: m = min(m, Dn(F, p[0]))
    return m
def sumD(ge, F): return sum(Dp(ge, F, j) for j in range(9))
def full(A, F):
    return all((x == y and not has(A, x, y)) or (x != y and (has(A, x, y) or has(F, x, y))) for x in range(9) for y in range(9))
def adjOf(A): return [sum(1 << w for w in range(9) if has(A, v, w)) for v in range(9)]
def allpaths(adj, k):
    res = {}
    def dfs(path, used):
        x = path[-1]
        if len(path) == k:
            p, q = path[0], path[-1]; key = (min(p, q), max(p, q))
            if key not in res: res[key] = list(path) if p < q else list(reversed(path))
            return
        for y in range(9):
            if (adj[x] >> y) & 1 and not (used >> y) & 1:
                path.append(y); dfs(path, used | (1 << y)); path.pop()
    for s in range(9): dfs([s], 1 << s)
    return res
def qhdata(A, a):
    adj = adjOf(A)
    w7 = sorted(allpaths(adj, 7).values()); w6 = sorted(allpaths(adj, 6).values())
    return masks(w7), masks(w6), w7, w6, a

def check(ge, Pp, Pm, survs, t, A, F, qh):
    k = t[0]
    if k == 'F':
        c = t[1]
        return witOK(A, c) and check(ge, Pp, Pm, survs, t[2], A, add(F, c[0], c[1]), qh)
    if k == 'inc':
        return (t[1], t[2]) in Pp and check(ge, Pp, Pm, survs, t[3], add(A, t[1], t[2]), F, qh)
    if k == 'exc':
        return (t[1], t[2]) in Pm and check(ge, Pp, Pm, survs, t[3], A, add(F, t[1], t[2]), qh)
    if k == 'S':
        return (check(ge, Pp, Pm, survs, t[3], add(A, t[1], t[2]), F, qh) and
                check(ge, Pp, Pm, survs, t[4], A, add(F, t[1], t[2]), qh))
    if k == 'sum': return sumD(ge, F) < 40
    if k == 'deg': return (t[1], t[2]) in ge and Dn(F, t[1]) < cntA(A, t[2])
    if k == 'qh':
        R7, R6, w7, w6, a = qhdata(A, t[1])
        qh[id(t)] = (w7, w6, a)
        return (all(pathOK(A, 7, c) for c in w7) and all(pathOK(A, 6, c) for c in w6) and noself(R7) and noself(R6)
                and abound(R7, a) and 6 * a + sumD(ge, F) <= 92 and nd(A, R7, R6, 9, 0, 0, 0, 0))
    if k == 'surv':
        return A in survs and full(A, F)
    raise ValueError(k)

def survA(adj):
    A = 0
    for a in range(9):
        for b in range(9):
            if (adj[a] >> b) & 1: A |= 1 << (16 * a + b)
    return A

if __name__ == '__main__':
    roots = load()
    survs = []
    def collect(t):
        if t[0] == 'surv':
            A = survA(t[1])
            if A not in survs: survs.append(A)
        for x in t[1:]:
            if isinstance(x, tuple) and x and isinstance(x[0], str): collect(x)
    for r, t in roots: collect(t)
    print('survivors', len(survs), flush=True)
    QH = {}
    for r, t in roots:
        if not check(geOf(r), PpOf(r), PmOf(r), survs, t, 0, 0, QH): print('FAIL root', r); sys.exit(1)
    print('roots ok', len(roots), 'qh leaves', len(QH))
    # store qh witnesses keyed by traversal order
    pickle.dump({'roots': roots, 'survs': survs, 'qh': {k: v for k, v in QH.items()}}, open(os.path.join(HERE, 'trees.pkl'), 'wb'))
