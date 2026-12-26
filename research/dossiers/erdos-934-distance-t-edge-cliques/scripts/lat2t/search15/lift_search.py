# Round 15 part 2: structured search at t = 4 over Z_m-voltage lifts with mixed fibre sizes.
# Lifts make Z_m act with fibres as vertex orbits, so the incompatible-pair count needs only one representative edge per orbit.
# Seeds:
#   'B'   Escape B: K_{2,2} twin bridges = voltage pairs {g, g + m_b/2} on the same base pair (C4-rich bridges)
#   'A'   Escape A: two-scale biregular pools = fibres of size m and m/2 (degrees 1 into half-size fibres, 2 back)
#   'AB'  both
#   'R'   control: plain random voltages
# Objective: incompatible edge pairs (t = 4: all four endpoint distances > 3), with H = E(G). Zero => full t-clique.
import sys, json, time, math, random
import numpy as np
from collections import deque
T = 4
class Lift:
    def __init__(s, m, fs, darts):
        # fs[a] = fibre size (divides m); darts = list of (a, b, g): orbit of ((a,0),(b,g)) under Z_m
        s.m, s.fs, s.darts = m, fs, darts
    def build(s):
        m, fs = s.m, s.fs
        off = np.cumsum([0] + fs); s.off = off; N = off[-1]; s.N = N
        es = set()
        orbit_rep = []
        for (a, b, g) in s.darts:
            orb = set()
            for k in range(m):
                x = off[a] + (k % fs[a]); y = off[b] + ((g + k) % fs[b])
                if x == y: return False
                e = (x, y) if x < y else (y, x)
                orb.add(e)
            if orb & es: return False   # multi-edge
            es |= orb; orbit_rep.append(((off[a], off[b] + (g % fs[b])), len(orb)))
        s.E = np.array(sorted(es), dtype=np.int64)
        deg = np.bincount(s.E.ravel(), minlength=N); s.deg = deg
        s.adj = [[] for _ in range(N)]
        for x, y in s.E: s.adj[x].append(y); s.adj[y].append(x)
        s.orbit_rep = orbit_rep
        # fibre index arrays for the shift action
        s.fib = np.zeros(N, dtype=np.int64); s.pos = np.zeros(N, dtype=np.int64)
        for a, f in enumerate(fs): s.fib[off[a]:off[a+1]] = a; s.pos[off[a]:off[a+1]] = np.arange(f)
        return True
    def bfs(s, src):
        d = np.full(s.N, 99, dtype=np.int16); d[src] = 0; q = deque([src])
        while q:
            x = q.popleft()
            if d[x] >= T - 1: continue
            for y in s.adj[x]:
                if d[y] == 99: d[y] = d[x] + 1; q.append(y)
        return d
    def score(s):
        # sum over unordered incompatible pairs
        fs = np.array(s.fs); D = {a: s.bfs(s.off[a]) for a in range(len(s.fs))}
        ex, ey = s.E[:, 0], s.E[:, 1]
        tot = 0
        for (x, y), osz in s.orbit_rep:
            a = s.fib[x]; b = s.fib[y]; g = s.pos[y]
            Dx = D[a]                      # x = (a,0)
            # distances from y = (b,g): d(y, z) = D_b(z shifted by -g within its fibre)
            sh = s.off[s.fib] + (s.pos - g) % fs[s.fib]
            Dy = D[b][sh]
            far = (Dx > T - 1) & (Dy > T - 1)
            tot += osz * int((far[ex] & far[ey]).sum())
        return tot // 2
def orbit(m, fs, off, a, b, g):
    o = set()
    for k in range(m):
        x = off[a] + (k % fs[a]); y = off[b] + ((g + k) % fs[b])
        if x == y: return None
        o.add((x, y) if x < y else (y, x))
    return o
def seed(kind, D, m, nf, rng):
    fs = [m] * nf
    if 'A' in kind:
        for a in rng.sample(range(nf), max(1, nf // 3)): fs[a] = m // 2
    off = np.cumsum([0] + fs); N = off[-1]
    deg = np.zeros(N, dtype=np.int64); es = set(); darts = []
    def add(a, b, g):
        o = orbit(m, fs, off, a, b, g)
        if o is None or (o & es): return False
        d2 = deg.copy()
        for x, y in o: d2[x] += 1; d2[y] += 1
        if d2.max() > D: return False
        deg[:] = d2; es.update(o); darts.append((a, b, g)); return True
    def add_many(lst):
        os_ = []
        for (a, b, g) in lst:
            o = orbit(m, fs, off, a, b, g)
            if o is None or (o & es) or any(o & q for q in os_): return False
            os_.append(o)
        d2 = deg.copy()
        for o in os_:
            for x, y in o: d2[x] += 1; d2[y] += 1
        if d2.max() > D: return False
        deg[:] = d2
        for o, dt in zip(os_, lst): es.update(o); darts.append(dt)
        return True
    if 'B' in kind:   # twin bridges: about a quarter of the degree in K_{2,2} pairs
        for _ in range(nf * D // 4):
            a, b = rng.sample(range(nf), 2)
            if fs[b] % 2: continue
            g = rng.randrange(fs[b]); add_many([(a, b, g), (a, b, g + fs[b] // 2)])
    tries = 0
    while tries < 4000:
        tries += 1
        need = [D - int(deg[off[a]:off[a+1]].max()) for a in range(nf)]
        cand = [a for a in range(nf) if need[a] > 0]
        if not cand: break
        a = rng.choice(cand); b = rng.choice(cand)
        add(a, b, rng.randrange(m))
    need = [D - int(deg[off[a]:off[a+1]].min()) for a in range(nf)]
    return Lift(m, fs, darts), need
def mutate(L, rng):
    d = list(L.darts); i = rng.randrange(len(d)); a, b, g = d[i]
    r = rng.random()
    if r < 0.6:
        d[i] = (a, b, rng.randrange(L.m))
    elif r < 0.8 and len(d) > 1:   # rewire two darts, preserving degree contributions when fibre sizes allow it
        j = rng.randrange(len(d)); c, e, h = d[j]
        if L.fs[b] == L.fs[e]: d[i], d[j] = (a, e, rng.randrange(L.m)), (c, b, rng.randrange(L.m))
    else:                          # B-move: turn dart into / out of a twin pair by setting g' = g_other + fs/2
        js = [j for j, (c, e, h) in enumerate(d) if j != i and c == a and e == b]
        if js and L.fs[b] % 2 == 0: c, e, h = d[js[0]]; d[i] = (a, b, (h + L.fs[b] // 2) % L.m)
    return Lift(L.m, L.fs, d)
if __name__ == '__main__':
    kind, D, m, nf, secs, sd = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6])
    rng = random.Random(sd); t0 = time.time()
    while True:
        L, need = seed(kind, D, m, nf, rng)
        if max(need) <= 1 and L.build(): break
        if time.time() - t0 > 120: print(json.dumps(dict(kind=kind, D=D, m=m, nf=nf, error='seed failed'))); sys.exit()
    f = L.score(); best = (f, L); T0 = max(1.0, f / 300); it = acc = 0
    while time.time() - t0 < secs and f > 0:
        it += 1; Tc = T0 * (1 - (time.time() - t0) / secs) + 1e-3
        L2 = mutate(L, rng)
        if not L2.build(): continue
        if L2.deg.max() > D: continue
        f2 = L2.score()
        if f2 <= f or rng.random() < math.exp(-(f2 - f) / Tc):
            L, f = L2, f2; acc += 1
            if f < best[0]: best = (f, L)
    f, L = best; Ecount = len(L.E); tot_pairs = Ecount * (Ecount - 1) // 2
    rec = dict(kind=kind, D=D, m=m, nf=nf, N=int(L.N), E=Ecount, ratio_if_clique=Ecount / D**4, best_incompat=f,
               incompat_frac=f / tot_pairs, iters=it, acc=acc, secs=round(time.time() - t0), darts=L.darts, fs=L.fs)
    try:
        import edgeclique as EC
        Rm = EC.reach([np.array(a) for a in L.adj], L.N, T - 1); C = EC.compat_matrix(L.E, Rm); Hm = EC.peel(C.copy())
        rec['peeled_H'] = int(Hm.sum()); rec['ratio_H'] = int(Hm.sum()) / D**4
    except MemoryError:
        rec['peeled_H'] = None
    print(json.dumps(rec), flush=True)
