# exp06 brute-force soundness self-test (native): tiny instances (support S of m has 2-3 U vertices, sum m <= 3, small D),
# exhaustive enumeration of all graphs on U+W (S-W pairs in {none,G,C}, W-W pairs in {0,1}) with exactly m_x C-edges at x,
# degrees <= D, the strong-clique condition on U-W C-edges, and C8-freeness. Compares with satw.solve.
# A brute-force SAT with satw UNSAT is a soundness bug.
import itertools, random, sys
sys.path.insert(0, '.'); from satw import solve, find_c8s
def brute(GU, m, D):
    U = 7; S = [x for x in range(U) if m[x]]; N = sum(m); GUs = {tuple(sorted(e)) for e in GU}
    adjU = lambda x, y: tuple(sorted((x, y))) in GUs
    degU = [sum(1 for y in range(U) if y != x and adjU(x, y)) for x in range(U)]
    SW = [(x, w) for x in S for w in range(N)]; WW = list(itertools.combinations(range(N), 2))
    for st in itertools.product(range(3), repeat=len(SW)):
        if any(sum(1 for (x, w), s in zip(SW, st) if x == y and s == 2) != m[y] for y in S): continue
        if any(degU[y] + sum(1 for (x, w), s in zip(SW, st) if x == y and s) > D for y in S): continue
        Ce = [(x, w) for (x, w), s in zip(SW, st) if s == 2]; Ge = {(x, w) for (x, w), s in zip(SW, st) if s}
        for hs in itertools.product((0, 1), repeat=len(WW)):
            H = {p for p, b in zip(WW, hs) if b}
            if any(sum(1 for (x, ww) in Ge if ww == w) + sum(1 for p in H if w in p) > D for w in range(N)): continue
            ok = True
            for (x, a), (y, b) in itertools.combinations(Ce, 2):
                if x == y or a == b: continue
                if not (adjU(x, y) or (x, b) in Ge or (y, a) in Ge or tuple(sorted((a, b))) in H): ok = False; break
            if not ok: continue
            n = U + N; adj = [0] * n
            for x, y in GUs: adj[x] |= 1 << y; adj[y] |= 1 << x
            for x, w in Ge: adj[x] |= 1 << (U + w); adj[U + w] |= 1 << x
            for a, b in H: adj[U + a] |= 1 << (U + b); adj[U + b] |= 1 << (U + a)
            if not find_c8s(n, adj, limit=1): return True
    return False
rng = random.Random(int(sys.argv[1])); stats = {}; bad = 0
for t in range(int(sys.argv[2])):
    D = rng.choice([2, 3, 4])
    while True:
        GU = [e for e in itertools.combinations(range(7), 2) if rng.random() < 0.35]
        if all(sum(1 for e in GU if x in e) <= D for x in range(7)): break
    S = rng.sample(range(7), rng.choice([2, 3])); m = [0] * 7
    for _ in range(rng.choice([2, 3])): m[rng.choice(S)] += 1
    b = brute(GU, m, D); r = solve(GU, m, D, 60)['status']
    key = ('SAT' if b else 'UNSAT', r); stats[key] = stats.get(key, 0) + 1
    if b and r == 'UNSAT': bad += 1; print('BAD', GU, m, D, flush=True)
print('BFSELFTEST', stats, 'bad', bad)
