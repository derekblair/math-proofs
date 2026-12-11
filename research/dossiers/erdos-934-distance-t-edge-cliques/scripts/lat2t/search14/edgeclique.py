# Generic exact evaluator for t-cliques in L(G)^t: edges e,f compatible iff min endpoint distance <= t-1.
import numpy as np
def reach(adjl, N, r):
    # boolean matrix R[a,b] = d(a,b) <= r  (BFS from each vertex, numpy)
    R = np.zeros((N, N), dtype=bool)
    for s in range(N):
        seen = np.zeros(N, bool); seen[s] = True; fr = [s]
        for _ in range(r):
            nb = np.unique(np.concatenate([adjl[x] for x in fr])) if fr else np.array([], int)
            nb = nb[~seen[nb]]; seen[nb] = True; fr = list(nb)
        R[s] = seen
    return R
def compat_matrix(edges, R):
    a = edges[:, 0]; b = edges[:, 1]
    Ra, Rb = R[a], R[b]  # E x N
    C = Ra[:, a] | Ra[:, b] | Rb[:, a] | Rb[:, b]
    return C
def peel(C):
    # heuristic max clique in compat graph: repeatedly delete the vertex with most non-neighbours
    E = len(C); alive = np.ones(E, bool); non = (~C).sum(axis=1).astype(np.int64)
    np.fill_diagonal(C, True)
    non = (~C).sum(axis=1).astype(np.int64)
    while True:
        cand = np.where(alive)[0]; k = cand[np.argmax(non[cand])]
        if non[k] == 0: break
        alive[k] = False; non -= (~C[k]).astype(np.int64)
    # greedy re-add
    for k in np.where(~alive)[0]:
        if C[k, alive].all(): alive[k] = True
    return alive
