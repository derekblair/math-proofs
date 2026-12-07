# H_mass window (a): generalized-quadrangle pieces (t-1 = 4, t = 5). Piece K = incidence graph of W(q) (GQ(q,q)), (q+1)-regular,
# girth 8, |K| = 2(q+1)(q^2+1) ~ 2(Delta/2)^3 << sigma Delta^4. Inside the piece: W_K = q_4(A_K) (NB 4-walk counts), M_K = distance-4
# indicator, D_K = W_K - M_K (excess walks), z = normalized bipartition vector. Compare
#   m_max-style term  ||D_K||_F^2 / |K|  (per-vertex Frobenius, what C3(4) uses)  vs  column term ||D_K z||^2  vs  (Delta/2)^{2t-2} = (q+1)^8.
import sys, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from e1_r8_design import pg3
from itertools import combinations
def W(q):
    pts, lines = pg3(q)
    def symp(a, b): return (a[0]*b[1] - a[1]*b[0] + a[2]*b[3] - a[3]*b[2]) % q
    iso = [L for L in lines if all(symp(pts[a], pts[b]) == 0 for a, b in combinations(sorted(L), 2))]
    return pts, iso
for q in (2, 3, 4) if False else (2, 3):
    pts, L = W(q); P = len(pts); n = P + len(L); A = np.zeros((n, n))
    for i, l in enumerate(L):
        for p in l: A[p, P+i] = A[P+i, p] = 1
    d = int(A.sum(1).max()); assert set(A.sum(1)) == {q+1}
    Q = [np.eye(n), A.copy(), A @ A - d*np.eye(n)]
    for k in range(3, 5): Q.append(A @ Q[-1] - (d-1)*Q[-2])
    Wk = Q[4]
    # distances
    import collections
    dist = np.full((n, n), 99)
    for s in range(n):
        dist[s, s] = 0; dq = collections.deque([s])
        while dq:
            a = dq.popleft()
            for b in np.nonzero(A[a])[0]:
                if dist[s, b] == 99: dist[s, b] = dist[s, a] + 1; dq.append(b)
    M = (dist == 4).astype(float); Dk = Wk - M
    z = np.array([1.0]*P + [-1.0]*len(L)); z /= np.linalg.norm(z)
    print(f"W({q}): |K|={n} deg={d} | ||D_K||_F^2/|K| = {(Dk**2).sum()/n:.1f} | ||D_K z||^2 = {np.linalg.norm(Dk@z)**2:.1f} | ||M_K z||^2 = {np.linalg.norm(M@z)**2:.1f}"
          f" | (Delta/2)^8 = (q+1)^8 = {(q+1)**8} | rowsum bound d(d-1)^3 squared = {(d*(d-1)**3)**2} | max D entry {Dk.max():.0f} (= q, i.e. ~Delta/2)")
