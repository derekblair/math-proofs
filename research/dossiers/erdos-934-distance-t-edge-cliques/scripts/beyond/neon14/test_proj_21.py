"""
Test whether a genuine rank-r scaled orthogonal projector W = sigma * Pi
(size B x B, sigma = B / sqrt(r/2), so ||W||_F^2 = 2 B^2 and W_aa = sqrt(2r))
can approximate a symmetric matrix U with entries in {+2, -1} (1/3 twos, 2/3 -1s)
to small relative Frobenius error delta = ||W - U||_F^2 / (2 B^2) << 1.

Also check Brouwer-style SRG parameters with k ~ v/3 and f/v = 2*delta.
"""
import numpy as np


def test_alternating_proj(r, B, n_iter=300, seed=0):
    rng = np.random.default_rng(seed)
    sigma = B / np.sqrt(r / 2.0)

    # Start from a random symmetric {+2, -1} matrix with 1/3 +2 and 2/3 -1
    R = rng.random((B, B))
    R = np.triu(R, 1)
    R = R + R.T
    U = np.where(R < 1.0 / 3.0, 2.0, -1.0)
    np.fill_diagonal(U, 0.0)

    # Also test starting from an actual random rank-r projector
    Q, _ = np.linalg.qr(rng.standard_normal((B, r)))
    W = sigma * (Q @ Q.T)

    best_rel_err = 1e9
    for it in range(n_iter):
        # Project W onto {+2, -1} off-diagonal (with ~1/3 twos, 2/3 -1s)
        # Nearest entry in {+2, -1} has threshold 0.5
        U = np.where(W >= 0.5, 2.0, -1.0)
        np.fill_diagonal(U, 0.0)

        # Compute error before updating W
        rel_err = np.sum((W - U) ** 2) / (2.0 * B * B)
        if rel_err < best_rel_err:
            best_rel_err = rel_err

        # Project U onto {sigma * Pi : Pi rank-r orthogonal projector}
        # Best Frobenius approximation of symmetric U by sigma * Pi (rank r)
        # maximizes tr(U * sigma * Pi) = sigma * sum_{top r eigs of U}
        vals, vecs = np.linalg.eigh(U)
        top = vecs[:, -r:]
        W = sigma * (top @ top.T)

    frac_plus2 = np.mean(U[np.triu_indices(B, 1)] > 0)
    diag_mean = np.mean(np.diag(W))
    diag_err = np.sum((np.diag(W) - np.diag(U)) ** 2) / (2.0 * B * B)
    off_err = (np.sum((W - U) ** 2) - np.sum((np.diag(W) - np.diag(U)) ** 2)) / (2.0 * B * B)
    frob4_W = np.sum(W ** 4) / (B * B)
    frob4_U = np.sum(U ** 4) / (B * B)
    print(f"r={r:3d}, B={B:4d} (B/r={B/r:5.1f}): best_rel_err={best_rel_err:.5f} "
          f"(diag={diag_err:.5f}, off={off_err:.5f}), frac+2={frac_plus2:.3f}, "
          f"mean_diag_W={diag_mean:.2f} (pred sqrt(2r)={np.sqrt(2*r):.2f}), "
          f"||W o W||_F^2/B^2={frob4_W:.2f}, ||U o U||_F^2/B^2={frob4_U:.2f}")


def test_exact_srg_candidates():
    print("\n=== Checking small exact SRG(v, k, lam, mu) with k ~ v/3 and small f/v ===")
    # Check Paley/cyclotomic or general feasible SRGs with k ~ v/3, f << v
    # Recall for SRG: k(k - lam - 1) = mu(v - k - 1), and r, s are roots of x^2 - (lam-mu)x - (k-mu) = 0
    # Parametrize by negative eigenvalue s = -m (integer m >= 2) and positive eigenvalue r_eig = p (integer)
    # We want k ~ v/3 and f = -k(s+1)(k-s) / ((k+rs)(r-s)) small compared to v.
    found = []
    for s in range(-2, -12, -1):  # s = -2..-11
        for p in range(2, 200):
            # In an SRG with eigenvalues p > 0 > s, mu = k + p*s, lam = mu + p + s
            # v = 1 + k + k(k - lam - 1)/mu
            # Try k such that mu > 0 and k ~ v/3
            # Recall k / v ~ 1/3 => mu = k + p*s, wait k(k-lam-1)/mu ~ 2k => k - lam - 1 ~ 2*mu => k - (p+s) - 1 ~ 3*mu = 3k + 3ps
            # => 2k ~ -3ps - (p+s) - 1 => k ~ -(3/2) p s
            k_approx = int(round(-1.5 * p * s))
            for k in range(max(1, k_approx - 5), k_approx + 6):
                mu = k + p * s
                if mu <= 0:
                    continue
                lam = mu + p + s
                if lam < 0:
                    continue
                num = k * (k - lam - 1)
                if num <= 0 or num % mu != 0:
                    continue
                v = 1 + k + num // mu
                # Check multiplicities f, g integer:
                # f + g = v - 1, f*p + g*s = -k => f(p - s) = -(v-1)*s - k
                denom = p - s
                f_num = -(v - 1) * s - k
                if f_num <= 0 or f_num % denom != 0:
                    continue
                f = f_num // denom
                g = (v - 1) - f
                if g <= 0:
                    continue
                # Check Krein conditions
                if (p + 1) * (k + p + 2 * p * s) > (k + p) * (s + 1) ** 2:
                    continue
                if (s + 1) * (k + s + 2 * p * s) > (k + s) * (p + 1) ** 2:
                    continue
                # Check absolute bound
                if v > f * (f + 3) // 2:
                    continue
                if 0.30 <= k / v <= 0.37 and f / v <= 0.15:
                    # Relative error of M_0 = (v / sqrt(f/2)) * Pi_f against U in {+2, -1}
                    # Actually compute exact relative error!
                    # Diagonal of W = sqrt(2f), off-diag on edges = sqrt(2f) * (p/k) ... wait:
                    # Pi_f = (f/v) (I + (p/k) A + (-p-1)/(v-1-k) A_bar)
                    # Scaled by sigma = v / sqrt(f/2) => W_diag = sqrt(2f)
                    # W_edge = sqrt(2f) * (p / k)
                    # W_nonedge = sqrt(2f) * (-p - 1) / (v - 1 - k)
                    w_diag = np.sqrt(2 * f)
                    w_edge = w_diag * (p / k)
                    w_non = w_diag * (-p - 1) / (v - 1 - k)
                    err = (v * (w_diag ** 2) + v * k * (w_edge - 2.0) ** 2 + v * (v - 1 - k) * (w_non + 1.0) ** 2) / (2.0 * v * v)
                    found.append((err, v, k, lam, mu, f, p, s, w_edge, w_non))
    found.sort()
    for row in found[:15]:
        err, v, k, lam, mu, f, p, s, we, wn = row
        print(f"err={err:.5f}: srg({v},{k},{lam},{mu}), f={f} (f/v={f/v:.4f}), p={p}, s={s}, "
              f"W_edge={we:.3f}, W_non={wn:.3f}")


if __name__ == '__main__':
    print("=== Alternating projections: rank-r scaled projector vs {+2, -1} ===")
    for r in [8, 16, 32]:
        for mult in [5, 10, 20, 40]:
            if r * mult <= 1200:
                test_alternating_proj(r, r * mult, n_iter=200)
    test_exact_srg_candidates()
