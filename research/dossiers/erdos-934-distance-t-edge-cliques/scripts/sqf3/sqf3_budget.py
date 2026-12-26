# CANDIDATE (round 8). t=3 port of the SQRT_FREE budget: general-t per-root bounds at t=3 (D-set empty, dbar=0), L2 test (1-u^2)(u-1/4)^2,
# Err_G with 7 rho-bar (Remark rem:rho7), c_Delta=55/Delta (Lemma D at t=3). Original header:
# SQRT_FREE budget (t >= 4): TGEN_L2 (verified, VERDICT6) + Lemmas A-D (ideas due to Neon E934-12),
# re-derived independently (notes/SQRT_FREE.md); own constants, conservative where my derivation differs from Neon's:
#  - K_L2 via balanced edges, c=max(1/2,eta1/(2theta)), plus an unbalanced-edge term (E934-12 uses all of E' with c=max(1/2,1/(4theta)); both valid, E934-13)
#  - M_t square of deviation: 2*devB^2 <= 4*6.3^2 rho_cap rho + 4*16 R2sq_t,  R2sq_t = 3.1^2 R2sq_{t-1}
#  - M_{t-1} excess mass (rho + zeta + d) as in TGEN_L2;  W(A*) <= 7 eps'
#  - Lemma D in pointwise form: c_Delta = 55/Delta.
from mpmath import mp, mpf, sqrt, log10, floor
mp.dps = 300
K3 = mpf(44); KOUT_T = mpf(1000); RHO_LOW = mpf('3.1')
def consts(t, theta, eta1, zc, epc, eps):
    q = 1 - zc; h = mpf('0.5') - eta1
    Kwm = (16/q**2 + 2/q)/theta
    e_up = min(mpf(1), mpf('0.5') + zc + 2*t*eps + (8 + Kwm)*epc)
    kL = sqrt(2*e_up)/(h*q**2); kL2 = 1/(theta*q**3*h) + 2*eta1/(h**2*q**2)      # L2.md L1(e)
    KB = (16/q**3 + 2/q**2)/h                                                     # sum_B(w-m) <= KB eps' j Δ^{t-1}
    KU = 2/(eta1**2*q**2)                                                         # #unbal <= KU eps' Δ^t
    KsB = 2/(h*q)                                                                 # sum_B s <= KsB eps' Δ^t
    Kom = 7 + 2*(1-theta)/theta*KU + 2/(theta*q)                                  # Lemma A
    c = max(mpf('0.5'), eta1/(2*theta))
    KL2 = (2*c/q**3 + eta1**2*(KsB + 2*KU)/q)/h                                   # Lemma B (with unbal term)
    KSd = 2*(1/(theta*q**3) + eta1*KU/q + KL2 + eta1*KB + eta1*KsB/q)             # Lemma B
    KeP = 1 + Kom + KU + KsB + 7/((1-theta)*q)                                    # e_P eps'-coefficient (zeta: 4.15)
    return dict(q=q, kL=kL, kL2=kL2, KB=KB, KU=KU, KsB=KsB, Kom=Kom, KL2=KL2, KSd=KSd, KeP=KeP)
def prim(t, eps, ep, zeta, C):
    Lw = C['kL']*sqrt(ep) + C['kL2']*ep; Lm = Lw + C['KB']*ep
    om = C['Kom']*ep; Sd = C['KSd']*ep; L2sq = C['KL2']*ep; U = C['KU']*ep
    d2 = zeta + 2*(t-1)*eps + (1 + C['KB'])*ep + om
    d3 = 4*(t-1)*eps + 2*(ep + om)/C['q'] + 2*Sd
    return dict(Lw=Lw, Lm=Lm, om=om, Sd=Sd, L2sq=L2sq, U=U, d2=d2, d3=d3)
def lamC_of(t, eps, theta, eta1):
    z0 = mpf('1.01')*2*eps/(1-2*eps)**(t-1)
    C = consts(t, theta, eta1, z0, eps, eps); r = prim(t, eps, eps, z0, C)
    return 2*2*eps + 2*r['Sd'] + 4*r['om']/(1-z0) + KOUT_T*t*eps, z0
def coeffs(t):
    if t == 3: return {0: mpf(1)/16, 1: mpf(-1)/2, 2: mpf(15)/16, 3: mpf(1)/2, 4: mpf(-1)}   # L2 test (1-u^2)(u-1/4)^2 >= 0
    if t % 2 == 0: return {t: mpf(1), t+1: mpf(-1)}
    k = 12*(t-1)*mpf(4)**(-t)
    return {0: 3*(t-2)*mpf(4)**(-t), 1: -k, t-1: mpf(1), t: k, t+1: mpf(-1)}
def budget(t, eps, zstar, theta=mpf('0.2'), eta1=mpf(1)/6, verbose=False):
    eps = mpf(eps); zstar = mpf(zstar); invD = 2*eps; n_lo = 3 - 2*eps
    phi = (K3/zstar + KOUT_T*t)*eps/n_lo
    if phi >= mpf('0.5'): return mpf(10), dict(phi=False)
    lam, z0 = lamC_of(t, eps, theta, eta1)
    zbar = (K3 + KOUT_T*t*zstar)*eps/(n_lo*(1-phi))
    epbar = eps + zbar/theta; epc = eps + zstar/theta
    C = consts(t, theta, eta1, zstar, epc, eps)
    r = prim(t, eps, epbar, zbar, C); rc = prim(t, eps, epc, zstar, C)
    rho = lam + r['d2'] + r['d3']; rho_cap = lam + rc['d2'] + rc['d3']
    dbar = (t-3)*(K3 + KOUT_T*t)*eps/(n_lo*(1-phi))
    extra = RHO_LOW*phi/(1-phi)
    Rt1 = R1 = rho + extra; Rt = mpf('3.1')*(rho + extra)
    R2t1 = rho_cap*rho + RHO_LOW**2*phi/(1-phi); R2t = mpf('3.1')**2*R2t1
    Xm = 6 + lam; X2 = Xm**2
    xB = 6*mpf(-0.5)**t; xN = 6*mpf(-0.5)**(t-1); aB = mpf(1)/3 + mpf(2)/3*mpf(-0.5)**t
    q = C['q']; Lw, Lm, om, Sd, L2sq, U = r['Lw'], r['Lm'], r['om'], r['Sd'], r['L2sq'], r['U']
    b1 = r['d2'] + (C['KB'] + C['KsB'] + 2*C['KU'])*epbar + mpf('3.15')*zbar      # ||b_k||_1 / Δ^{t-1}
    eP = invD + C['KeP']*epbar + mpf('4.15')*zbar
    sum_h = 2*Sd + 2*(t-1)*b1
    rem = (t-1)*b1 + 2*(t-1)*eP + sum_h + 2*aB*Sd + r['d2'] + 2*rho + Rt1 + zbar + mpf('1.01')*invD
    P1 = 2*Lw + rem
    P2sq = 8*L2sq + 2*(1 + 2*eta1)*rem
    devN = 3*rho + 4*Rt1; devB = mpf('6.3')*rho + 4*Rt
    lamB = r['d2'] + dbar + zbar
    M = {}
    M[0] = X2
    M[1] = 9*(1-zbar) - 54*(epbar + (t-1)*zbar) - 18*rho - 24*R1
    M[t-1] = xN**2 + (2*X2 - xN**2)*(rho + zbar + dbar) + 2*abs(xN)*(9*P1 + devN) + 162*P2sq + 4*9*rho_cap*rho + 64*R2t1
    M[t] = xB**2 + (X2 - xB**2)*lamB + (mpf('0.5') + eta1)*(2*abs(xB)*(9*P1 + devB) + 162*P2sq + 4*mpf('6.3')**2*rho_cap*rho + 64*R2t)
    SN = 1 - r['d2']; SB = 1 - 2*eps - 5*epbar - 2*U
    M[t+1] = mpf('0.5')*(xN**2*(SN - zbar) + xB**2*(SB - zbar)) - xN**2*dbar - xN**2*Lm - abs(xN)*(9*P1 + devN) - abs(xB)*(9*P1 + devB)
    c = coeffs(t)
    main = sum(cj*M[jj] for jj, cj in c.items())
    low = X2*sum(cj for cj in c.values() if cj > 0)
    rho_S = (1-phi)*rho + phi*RHO_LOW
    cD = 55*invD
    Gerr = sum(abs(cj) for cj in c.values())*(mpf('6.2') + Xm)*(cD + 7*rho_S)
    total = (1-phi)*main + phi*low + Gerr
    side = dict(theta_ok=(1-theta)*(1-zstar) >= mpf('0.737'), zs=zstar <= mpf(1)/20, eta1_ok=eta1 <= min(2*theta, mpf(1)/6),
                lam=lam <= mpf('0.1'), Sd_cap=rc['Sd'] <= mpf('0.05'),
                bal=mpf('0.5') - eps - mpf('2.5')*epc - rc['U'] - (mpf('0.5') + eta1)*rc['Lm'] >= 0, om1=rc['om'] <= 1,
                eps_small=eps <= mpf(1)/216000, main_neg=main < 0, rho_ok=rho <= RHO_LOW, rhocap=rho_cap <= RHO_LOW,
                z0=z0 < zstar, Dl=invD <= mpf(1)/324)
    if verbose:
        f = float
        print(f" t={t} eps=1e{f(log10(eps)):.2f} z*={f(zstar):.2e} phi={f(phi):.2e} rho={f(rho):.2e} P1={f(P1):.2e} P2sq={f(P2sq):.2e} Lw={f(Lw):.2e}")
        print("   M:", {jj: f(v) for jj, v in M.items()}, f" main={f(main):.4e} Gerr={f(Gerr):.3e} TOTAL={f(total):.4e} norm={f(total*4**t/(81 if t==3 else 54)):.3f}")
        print("   side", all(side.values()), {k: v for k, v in side.items() if not v})
    return total, side
def best(t, eps, **kw):
    b = None
    for k in range(20, 200):
        z = mpf(10)**(-mpf(k)/20); tt, s = budget(t, eps, z, **kw)
        if all(s.values()) and (b is None or tt < b[0]): b = (tt, z)
    return b
def threshold(t, lo=-200, hi=-6, **kw):
    lo, hi = mpf(lo), mpf(hi)
    for _ in range(30):
        mid = (lo + hi)/2; b = best(t, mpf(10)**mid, **kw)
        if b is not None and b[0] < 0: lo = mid
        else: hi = mid
    return lo
if __name__ == '__main__':
    import sys
    for t in [int(x) for x in sys.argv[1:]] or [3]:
        l = threshold(t); c = int(floor(l)) - 1; b = best(t, mpf(10)**c)
        print(f"== t={t}: eps0=10^{float(l):.3f} quote 1e{c}: total {float(b[0]):.4e}", flush=True); budget(t, mpf(10)**c, b[1], verbose=True)
