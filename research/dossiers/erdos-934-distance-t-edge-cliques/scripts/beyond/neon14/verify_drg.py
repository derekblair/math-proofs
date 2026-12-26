"""
Independent derivation and high-precision verification of the spectral data,
Krein parameters, L1 normalizations, and effective-rank / absolute-bound
quantities for the formal intersection array:
    {Delta, Delta-1, ..., Delta-1 ; 1, ..., 1, Delta/2}
of diameter t >= 2.

Written completely from scratch using mpmath (100 decimal digits).
"""
import mpmath as mp

mp.mp.dps = 100


def formal_drg_data(t, Delta):
    """Compute exact/high-precision eigenvalues, spherical functions,
    multiplicities, Krein parameters, and effective rank data for the
    formal DRG array of diameter t and valency Delta (even)."""
    D = mp.mpf(Delta)
    q = D - 1

    # Intersection array b_i, c_i, a_i for i = 0..t
    b = [D] + [q] * (t - 1) + [mp.mpf(0)]
    c = [mp.mpf(0)] + [mp.mpf(1)] * (t - 1) + [D / 2]
    a = [D - b[i] - c[i] for i in range(t + 1)]

    # Valencies k_i
    k = [mp.mpf(1)]
    for i in range(t):
        k.append(k[-1] * b[i] / c[i + 1])
    n = sum(k)

    # Symmetrized tridiagonal matrix S_{ij} = sqrt(k_i / k_j) L_{ij}
    # where (L u)_i = c_i u_{i-1} + a_i u_i + b_i u_{i+1}.
    # Note k_i b_i = k_{i+1} c_{i+1}, so S_{i,i+1} = sqrt(b_i c_{i+1}).
    S = mp.matrix(t + 1, t + 1)
    for i in range(t + 1):
        S[i, i] = a[i]
        if i < t:
            val = mp.sqrt(b[i] * c[i + 1])
            S[i, i + 1] = val
            S[i + 1, i] = val

    eigs, vecs = mp.eigsy(S)
    # Sort eigenvalues descending: theta_0 = Delta, bulk r=1..t-1, theta_psi ~ -Delta/2
    order = sorted(range(t + 1), key=lambda idx: -eigs[idx])
    eigs = [eigs[idx] for idx in order]

    # Recover spherical functions u_i (with u_0 = 1) directly via recurrence
    # (more accurate and gives exact normalization) and cross-check with eigsy.
    U = []
    mults = []
    for idx_pos, th in enumerate(eigs):
        u = [mp.mpf(1), th / D]
        for i in range(1, t):
            # c_i u_{i-1} + a_i u_i + b_i u_{i+1} = th u_i
            u_next = (th * u[i] - a[i] * u[i] - c[i] * u[i - 1]) / b[i]
            u.append(u_next)
        # Check boundary residual at i = t
        res = abs(c[t] * u[t - 1] + a[t] * u[t] - th * u[t])
        assert res < mp.mpf('1e-60') * (D ** 2), f"Residual too big: {res}"
        U.append(u)
        denom = sum(k[d] * u[d] ** 2 for d in range(t + 1))
        mults.append(n / denom)

    # Check sum of multiplicities == n
    assert abs(sum(mults) - n) < mp.mpf('1e-50') * n

    # Krein parameters q^k_{ij} = (m_i m_j / n) * sum_d k_d u_d^{(i)} u_d^{(j)} u_d^{(k)}
    # Also compute L1 scale L1(i,j,k) = sum_d (k_d / n) |u_d^{(i)} u_d^{(j)} u_d^{(k)}|
    # and signed sum S_norm(i,j,k) = sum_d (k_d / n) u_d^{(i)} u_d^{(j)} u_d^{(k)}
    # so ratio = S_norm / L1.
    neg_krein = []
    q_table = {}
    for i in range(t + 1):
        for j in range(i, t + 1):
            for l in range(j, t + 1):
                s_val = sum(k[d] * U[i][d] * U[j][d] * U[l][d] for d in range(t + 1))
                l1_val = sum(k[d] * abs(U[i][d] * U[j][d] * U[l][d]) for d in range(t + 1))
                q_ijl = (mults[i] * mults[j] / n) * s_val
                q_table[(i, j, l)] = (s_val / n, l1_val / n, q_ijl)
                if s_val < -mp.mpf('1e-60') * l1_val:
                    neg_krein.append((i, j, l, s_val / l1_val, l1_val / n, q_ijl))

    # Effective rank of Psi o Psi where Psi = sum_d u_d^{(psi)} A_d = (n / m_psi) E_psi
    # Index t is theta_psi (smallest eigenvalue ~ -Delta/2).
    psi_idx = t
    u_psi = U[psi_idx]
    m_psi = mults[psi_idx]
    # Exact Psi = (n/m_psi) E_psi:
    # tr(Psi o Psi) = n * u_psi[0]^2 = n
    # ||Psi o Psi||_F^2 = n * sum_d k_d u_psi[d]^4
    tr_M = n
    frob2_M = n * sum(k[d] * (u_psi[d] ** 4) for d in range(t + 1))
    eff_rank_exact = (tr_M ** 2) / frob2_M

    # Also for exact (-1/2)^d matrix Psi_0:
    frob2_M0 = n * sum(k[d] * (mp.mpf(1) / 16) ** d for d in range(t + 1))
    eff_rank_psi0 = (n ** 2) / frob2_M0

    abs_bound_rhs = m_psi * (m_psi + 1) / 2

    return {
        't': t, 'Delta': Delta, 'n': n, 'k': k,
        'eigs': eigs, 'U': U, 'mults': mults,
        'neg_krein': neg_krein, 'q_table': q_table,
        'm_psi': m_psi, 'eff_rank_exact': eff_rank_exact,
        'eff_rank_psi0': eff_rank_psi0, 'abs_bound_rhs': abs_bound_rhs,
    }


def main():
    print("=== FORMAL DRG VERIFICATION (Delta = 10^10) ===")
    D = 10 ** 10
    for t in [2, 3, 4, 5, 6, 7, 8]:
        res = formal_drg_data(t, D)
        m_psi = res['m_psi']
        pred_m_psi = 2 * (4 ** (t - 1))
        th_psi = res['eigs'][-1]
        pred_th_psi = -mp.mpf(D) / 2 - 1
        print(f"\n--- t = {t}, Delta = {D} ---")
        print(f"n / (3*D^(t-1)) = {mp.nstr(res['n'] / (3 * mp.mpf(D)**(t-1)), 12)}")
        print(f"theta_psi = {mp.nstr(th_psi, 14)}  (pred -D/2 - 1 = {mp.nstr(pred_th_psi, 14)})")
        print(f"m_psi = {mp.nstr(m_psi, 12)}  (pred 2*4^(t-1) = {pred_m_psi})")
        # Print bulk eigenvalues scaled by sqrt(D)
        bulk_str = [mp.nstr(res['eigs'][r] / mp.sqrt(D), 6) for r in range(1, t)]
        pred_bulk = [mp.nstr(2 * mp.cos(r * mp.pi / t), 6) for r in range(1, t)]
        print(f"bulk eigs / sqrt(D): {bulk_str}  (pred 2cos(r*pi/t): {pred_bulk})")
        print(f"Negative Krein triples (sorted indices i<=j<=l, where {t}=psi):")
        for (i, j, l, ratio, l1_scale, q_val) in res['neg_krein']:
            print(f"  ({i},{j},{l}): S/L1 = {mp.nstr(ratio, 8)}, L1_scale = {mp.nstr(l1_scale, 8)}, "
                  f"q^l_ij = {mp.nstr(q_val, 8)}")
        # Also check eigenvalues of (Psi o Psi) on each eigenspace
        print(f"Effective rank tr(M)^2/||M||_F^2 = {mp.nstr(res['eff_rank_exact'], 10)}, "
              f"m_psi(m_psi+1)/2 = {mp.nstr(res['abs_bound_rhs'], 10)}, "
              f"ratio = {mp.nstr(res['eff_rank_exact'] / res['abs_bound_rhs'], 10)} (pred 4/3 = 1.333333333)")
        # Also check trace/eigenvalue comparison for M = Psi o Psi
        u_psi = res['U'][-1]
        for r in range(t + 1):
            lam_r = sum(res['k'][d] * (u_psi[d] ** 2) * res['U'][r][d] for d in range(t + 1))
            if r == 0 or r == t or r in (1, 2):
                print(f"  eig_{r}(Psi o Psi) = {mp.nstr(lam_r, 8)}, m_r * eig_r / n = {mp.nstr(res['mults'][r]*lam_r/res['n'], 8)}")

    print("\n=== SMALL / FINITE DELTA CHECK (t = 3, 4, 5) ===")
    for t in [2, 3, 4, 5]:
        for D in [4, 6, 8, 10, 16, 20, 50, 100]:
            res = formal_drg_data(t, D)
            negs = [(i, j, l, float(ratio)) for (i, j, l, ratio, _, _) in res['neg_krein']]
            print(f"t={t}, D={D:3d}: m_psi={float(res['m_psi']):10.4f}, "
                  f"eff_r/abs={float(res['eff_rank_exact']/res['abs_bound_rhs']):.5f}, "
                  f"neg_krein={[(a,b,c,round(r,4)) for a,b,c,r in negs]}")


if __name__ == '__main__':
    main()
