# exp06 ground truth (native): random REAL configurations (G[U] random on 7 vertices, a clique K of G[U] carrying pendant C-edges,
# m_x = #pendants <= 9 - deg_U(x)); these are C8-free strong cliques with every C-edge meeting U, so satw.solve must return SAT.
import random, itertools, json, sys
sys.path.insert(0, '.'); from satw import solve
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); D = 9; res = []
for t in range(int(sys.argv[2]) if len(sys.argv) > 2 else 40):
    while True:
        GU = [e for e in itertools.combinations(range(7), 2) if rng.random() < 0.6]
        adj = {e for e in GU}
        K = [v for v in range(7) if rng.random() < 0.7]
        if all(tuple(sorted(p)) in adj for p in itertools.combinations(K, 2)) and K: break
    deg = [sum(1 for e in GU if x in e) for x in range(7)]
    m = [rng.randint(0, D - deg[x]) if x in K else 0 for x in range(7)]
    if sum(m) == 0 or sum(m) > 24: continue
    r = solve([list(e) for e in GU], m, D, 120); res.append(r['status']); print(t, r['status'], r['sec'], m, flush=True)
print('GROUNDTRUTH', {s: res.count(s) for s in set(res)})
