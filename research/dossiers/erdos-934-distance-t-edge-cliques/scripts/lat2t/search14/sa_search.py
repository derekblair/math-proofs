# Capped simulated annealing (round 14, part 3): Delta-regular graphs G on N vertices (optionally bipartite), t = 4.
# Objective: number of incompatible unordered edge pairs (endpoints at distance > 3), with H = E(G). Zero => full 4-clique,
# ratio = N*Delta/(2 Delta^4). At the end, peel the best G to a clique H and report |H|/Delta^4.
import sys, time, json, math, random, numpy as np, edgeclique as EC
def rand_regular(N, D, bip, rng):
    while True:
        if bip:
            L = [v for v in range(N//2) for _ in range(D)]; R = [v for v in range(N//2, N) for _ in range(D)]; rng.shuffle(R); E = list(zip(L, R))
        else:
            st = [v for v in range(N) for _ in range(D)]; rng.shuffle(st); E = list(zip(st[::2], st[1::2]))
        s = {(min(a, b), max(a, b)) for a, b in E}
        if len(s) == len(E) and all(a != b for a, b in E): return [tuple(e) for e in s]
def score(E, N):
    A = np.zeros((N, N), np.float32); e = np.array(E); A[e[:, 0], e[:, 1]] = 1; A[e[:, 1], e[:, 0]] = 1
    M = A + np.eye(N, dtype=np.float32); R = ((M @ M) > 0).astype(np.float32); R = ((R @ M) > 0).astype(np.float32)
    X = np.zeros((len(E), N), np.float32); X[np.arange(len(E)), e[:, 0]] = 1; X[np.arange(len(E)), e[:, 1]] = 1
    C = ((X @ R) @ X.T) > 0
    return int((~C).sum()) // 2, C
if __name__ == '__main__':
    D, N, bip, secs, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])
    rng = random.Random(seed); E = rand_regular(N, D, bip, rng); Es = set(E)
    f, _ = score(E, N); best = (f, list(E)); T0 = max(1.0, f / 200); t0 = time.time(); it = 0; acc = 0
    while time.time() - t0 < secs:
        it += 1; T = T0 * (1 - (time.time() - t0) / secs) + 1e-3
        i, j = rng.sample(range(len(E)), 2); (a, b), (c, d) = E[i], E[j]
        if bip: n1, n2 = (a, d), (c, b)          # a,c in L ; b,d in R (edges stored (L,R) since L < R)
        else: n1, n2 = ((a, d), (c, b)) if rng.random() < .5 else ((a, c), (b, d))
        n1 = (min(n1), max(n1)); n2 = (min(n2), max(n2))
        if n1[0] == n1[1] or n2[0] == n2[1] or n1 in Es or n2 in Es or n1 == n2: continue
        E2 = list(E); E2[i], E2[j] = n1, n2; f2, _ = score(E2, N)
        if f2 <= f or rng.random() < math.exp(-(f2 - f) / T):
            Es.discard(E[i]); Es.discard(E[j]); Es.add(n1); Es.add(n2); E = E2; f = f2; acc += 1
            if f < best[0]: best = (f, list(E))
        if f == 0: break
    f, C = score(best[1], N); H = EC.peel(C.copy()); h = int(H.sum())
    rec = dict(D=D, N=N, bip=bip, seed=seed, iters=it, accepted=acc, best_incompat_pairs=f, E=len(best[1]),
               ratio_if_clique=len(best[1]) / D**4, peeled_H=h, ratio_H=h / D**4)
    print(json.dumps(rec), flush=True)
    json.dump(dict(rec, edges=best[1]), open(f'sa_D{D}_N{N}_b{bip}_s{seed}.json', 'w'))
