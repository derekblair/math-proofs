import math

for t, log_eps in [(60, -24.58), (100, -33.11), (200, -53.98)]:
    eps = 10**log_eps
    alpha = math.sqrt(t * eps)
    # Config A: rho=1, m=t, c0=1/4, c=1
    mA = t
    c0 = 0.25
    kappaA = mA * (1 - c0) * 2**(-(t - 1))
    cfrobA = alpha**2 / mA
    sig2A = alpha**2 / (4 * mA)
    # Config B: rho=alpha, m=alpha/eps, delta=0
    rhoB = alpha
    mB = alpha / eps
    kappaB_pt = mB * (1 - c0) * 2**(-(t - 1))
    kappaB_avg = rhoB * kappaB_pt
    cfrobB = alpha / mB
    betaB = alpha / mB
    # Max alpha allowed by all rooted constraints: sqrt(t) * 2^(t/2) * eps
    alpha_max = math.sqrt(t) * (2**(t / 2)) * eps
    print(f"t={t:3d}, eps=10^{log_eps:.2f}, t*eps={t*eps:.2e}, alpha=sqrt(t*eps)={alpha:.2e}")
    print(f"  Config A (rho=1, m=t): kappa_bar={kappaA:.2e} (ratio to t*eps: {kappaA/(t*eps):.2e}), "
          f"||C||_F^2/j^2={cfrobA:.2e}, E[sig^2]={sig2A:.2e}")
    print(f"  Config B (rho=alpha, m=sqrt(t/eps)={mB:.2e} << 2^(t-1)={2**(t-1):.2e}): "
          f"kappa_pt={kappaB_pt:.2e}, kappa_bar={kappaB_avg:.2e} (ratio to t*eps: {kappaB_avg/(t*eps):.2e}), "
          f"||C||_F^2/j^2={cfrobB:.2e}, E[beta]={betaB:.2e}")
    print(f"  Max alpha consistent with all rooted constraints (~sqrt(t)*2^(t/2)*eps): {alpha_max:.2e}")
