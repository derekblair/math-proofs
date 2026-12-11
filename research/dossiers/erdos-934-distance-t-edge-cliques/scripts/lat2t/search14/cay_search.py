# Capped search (round 14, part 3): Cayley graphs Cay(G,S), |S| = Delta in {6,7,8}, t = 4.
# Clique condition for H = all edges: every two edges have endpoints at G-distance <= 3.
# Vertex-transitive => only edges at the identity need checking. Full clique => ratio = N/(2 Delta^3).
import sys, json, time, random, numpy as np, groups as Gr
def dist_from_e(T, gens, e, N):
    d = np.full(N, 99, dtype=np.int16); d[e] = 0; fr = np.array([e]); k = 0
    while len(fr):
        k += 1; nb = np.unique(T[fr][:, gens].ravel()); nb = nb[d[nb] == 99]; d[nb] = k; fr = nb
    return d
def incompat(T, inv, e, S):
    N = len(inv); d = dist_from_e(T, S, e, N)
    if d.max() == 99: return None, d
    g = np.arange(N); bad = 0
    for s in S:
        si = inv[s]
        for s2 in S:
            gs = T[g, s2]; m = np.minimum(np.minimum(d[g], d[gs]), np.minimum(d[T[si, g]], d[T[si, gs]]))
            bad += int((m > 3).sum())
    return bad, d
def rand_S(N, inv, e, Dl, rng):
    S = []
    invols = [x for x in range(N) if inv[x] == x and x != e]
    tries = 0
    while len(S) < Dl:
        tries += 1
        if tries > 1000: return None
        if Dl - len(S) == 1 or (invols and rng.random() < 0.25):
            if not invols: return None
            x = rng.choice(invols)
            if x not in S: S.append(x)
        else:
            x = rng.randrange(N)
            if x != e and inv[x] != x and x not in S: S += [x, int(inv[x])]
    return S[:Dl] if len(S) == Dl else None
def climb(G, Dl, rng, iters):
    T, inv, e = G; N = len(inv); best = None
    S = None
    while S is None: S = rand_S(N, inv, e, Dl, rng)
    b, _ = incompat(T, inv, e, S); b = 10**9 if b is None else b
    for it in range(iters):
        S2 = list(S)
        # replace one generator "unit" (inverse pair or involution)
        i = rng.randrange(Dl); x = S2[i]; j = S2.index(int(inv[x])) if inv[x] != x else i
        for k in sorted({i, j}, reverse=True): S2.pop(k)
        rest = Dl - len(S2); add = rand_S(N, inv, e, rest, rng)
        if add is None or set(add) & set(S2): continue
        S2 += add; b2, _ = incompat(T, inv, e, S2); b2 = 10**9 if b2 is None else b2
        if b2 <= b: S, b = S2, b2
        if b == 0: break
    return b, S
if __name__ == '__main__':
    budget = float(sys.argv[1]); seed = int(sys.argv[2]); rng = random.Random(seed); t0 = time.time()
    fams = []
    D6 = [('PSL(2,8)', lambda: Gr.psl2_8()), ('AGL(1,23)', lambda: Gr.semidirect(23, 22, 5)),
          ('S5xZ4', lambda: Gr.direct(Gr.sym(5), Gr.cyclic(4))), ('S5xZ5', lambda: Gr.direct(Gr.sym(5), Gr.cyclic(5))),
          ('A5xZ8', lambda: Gr.direct(Gr.alt(5), Gr.cyclic(8))), ('A5xZ9', lambda: Gr.direct(Gr.alt(5), Gr.cyclic(9))),
          ('A5xZ10', lambda: Gr.direct(Gr.alt(5), Gr.cyclic(10))), ('SL(2,7)xZ2', lambda: Gr.direct(Gr.psl2(7, proj=False), Gr.cyclic(2))),
          ('Z31:Z15', lambda: Gr.semidirect(31, 15, 2**1 if pow(2,15,31)==1 else 1)), ('Z109:Z4', lambda: Gr.semidirect(109, 4, 33)),
          ('Z73:Z8', lambda: Gr.semidirect(73, 8, 10)), ('Z61:Z10', lambda: Gr.semidirect(61, 10, 3**6 % 61))]
    D7 = [('AGL(1,29)', lambda: Gr.semidirect(29, 28, 2)), ('AGL(1,31)', lambda: Gr.semidirect(31, 30, 3)),
          ('S6', lambda: Gr.sym(6)), ('S5xZ6', lambda: Gr.direct(Gr.sym(5), Gr.cyclic(6))), ('S5xZ8', lambda: Gr.direct(Gr.sym(5), Gr.cyclic(8))),
          ('PGL(2,7)xZ3', lambda: Gr.direct(Gr.psl2(7, pgl=True), Gr.cyclic(3))), ('Z97:Z8', lambda: Gr.semidirect(97, 8, pow(5, 12, 97)))]
    D8 = [('PSL(2,13)', lambda: Gr.psl2(13)), ('PGL(2,11)', lambda: Gr.psl2(11, pgl=True)), ('SL(2,11)', lambda: Gr.psl2(11, proj=False)),
          ('Heis(11)', lambda: Gr.heis(11)), ('AGL(1,37)', lambda: Gr.semidirect(37, 36, 2)), ('S5xZ10', lambda: Gr.direct(Gr.sym(5), Gr.cyclic(10))),
          ('PSL(2,11)xZ2', lambda: Gr.direct(Gr.psl2(11), Gr.cyclic(2)))]
    out = []
    only = sys.argv[3].split(',') if len(sys.argv) > 3 else None
    for Dl, fl in ((6, D6), (7, D7), (8, D8)):
        for name, mk in fl:
            if only and name not in only: continue
            G = mk(); N = len(G[1]); lo, hi = 2*Dl**3, 3*Dl**3
            if not (lo < N <= hi): print(f'skip {name} N={N} outside ({lo},{hi}]', flush=True); continue
            per = budget / (len(only) if only else 26); t1 = time.time(); bestb, bestS = 10**9, None
            while time.time() - t1 < per:
                b, S = climb(G, Dl, rng, 60)
                if b < bestb: bestb, bestS = b, S
                if b == 0: break
            tot = N * Dl * Dl
            rec = dict(D=Dl, group=name, N=N, ratio_if_clique=N/(2*Dl**3), min_incompat=bestb, incompat_frac=bestb/tot, S=[int(x) for x in bestS] if bestS else None)
            out.append(rec); print(json.dumps(rec), flush=True)
            if bestb == 0: print('*** FULL CLIQUE FOUND ***', name, flush=True)
    json.dump(out, open(f'cay_search_s{seed}.json', 'w'))
