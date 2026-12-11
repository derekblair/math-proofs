# CANDIDATE. Numeric budget for Theorem C (notes/COND_2T3_PACKET.md, round 10d).
# Every constant re-derived in COND_2T3_PACKET.md App. A; the LATERAL_2T inputs (consts, lamC, UB_Gamma, DS(1),(3),(5),(6))
# are imported verbatim from lat2t_budget.py (verified, VERDICT9). One cap: G_ok := Gamma (zok = zs).
# Contradiction (Hoelder, Step 5):  Nbar - 4 Bbar > R_t^{2/5} Abar^{2/5} Bbar^{1/5}   =>  no such clique at this eps.
# Inputs of Theorem C: H_exp(C, delta') on every edge of E_Gamma^good and Delta >= Delta0 = K0 C^2 2^t/(t eps)^2.
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lat2t_budget as LB
from mpmath import mp, mpf, sqrt, log10
mp.dps = 50
def cond(t, eps, zs, ceta, cp, c64, alpha, lam, mu, dp, K0, out=False, Kpsi=mpf(1), mode='Hmass'):
    t = int(t); eps = mpf(eps); zs = mpf(zs); theta = mpf('0.2'); eta1 = mpf(1)/6
    eta0 = mpf(ceta)/t; etap = mpf(cp)/t; e64 = mpf(c64)/t; e0p = eta0 - zs/2
    if e0p <= 0 or etap <= 0 or etap >= mpf('0.5') or (mode == 'L64' and e64 >= mpf('0.25')): return mpf(10)**30, dict(e0p=False)   # round 11: guards (referee E934-20)
    invD = 2*eps; nlo = 3 - 2*eps
    smax = 3 + LB.lamC_of(t, eps, theta, eta1); lamC = smax - 3
    C = LB.consts(t, theta, eta1, zs, eps + zs/theta, eps); q = C['q']
    K3, KOUT = LB.K3, LB.KOUT
    phi = (K3/zs + KOUT*t)*eps/nlo                     # |S\Gamma|/|S|
    ZS = (K3 + KOUT*t)*eps/nlo; ZG = (K3 + KOUT*t*zs)*eps/nlo
    EG = eps + ZG/theta; epc = eps + zs/theta          # average and per-root cap of eps'
    D2 = ZG + 2*(t-1)*eps + (1 + C['KB'] + C['Kom'])*EG          # \hat D_2 (LATERAL_2T 6)
    D3 = 4*(t-1)*eps + 2*(1 + C['Kom'])*EG/q + 2*C['KSd']*EG     # \hat D_3
    d3cap = 4*(t-1)*eps + 2*(epc + C['Kom']*epc)/q + 2*C['KSd']*epc
    Sd = C['KSd']*epc; bmin = 2 - d3cap; bmax = 2 + 2*Sd; ymax = bmax - mpf(3)/4
    _, o = LB.budget(t, eps, zs, zs, mpf(t)/4, alpha=mpf('0.5'), lam=lam, mu=mu, out=True, strict=True)   # round 11: strict caps (VERDICT9)
    UB = o['UB']; sideL = o['side']
    Dsum = 2*(t-1)*eps + (1 + C['Kom'] + C['KS'])*EG             # sum_{E_Gamma} D / (Delta^t |S|)
    gam = 1/(q*(1 - phi) - phi - 8*Dsum)                          # Delta|S| / |E^good|
    if gam <= 0 or q < mpf('0.75'): return mpf(10)**30, dict(gam=False)
    KL2, KS, KB, KsB, KU = C['KL2'], C['KS'], C['KB'], C['KsB'], C['KU']
    Kz = KL2/(alpha*e0p)**2 + KB/((1 - alpha)*e0p)               # LATERAL 4.2(2) at trimming eta0
    C52 = 8*(KL2 + 4*KsB + mpf(4)/3*KB)
    # ---- pieces: low-degree components (Markov on D - dbar), small components (Lemma 6.4), R_t
    e1 = 1 - 2*eps - (5 + 2*KU + 2*Kz)*epc                        # 2E(L_1) >= e1 Delta^t (LATERAL 4.2(3)), side condition only
    # small low-degree components (dbar_K < (1/2 - eta')Delta): x m <= sqrt(K_L2 eps' m) + Lam_l  =>  m <= 4K_L2 eps'/x^2 + 2Lam_l/x
    Laml = 2*C['KSd']*EG + D2 + 2*eps + (5 + 2*KU + Kz)*EG
    flow = 4*KL2*EG/etap**2 + 2*Laml/etap
    Rt = 2*bmax*mpf(2)**(t-1)/(1 - 2*etap)**(t-1)                 # large := |K| >= (1/2)((1/2-eta')Delta)^{t-1}
    c0 = (1 - 2*etap)**(t-1)/2 - 4*(t-2)*(1 + 2*eta0)**(t-2)*eps  # Lemma 6.4 (Neon had 2 for 4)
    Xi = phi*smax + 2*(lamC + D2 + D3) + (18*bmax*KL2*EG/e64**2 + 6*bmax*KS*EG/e64 + 9*bmax**2*(2*eps + UB)/(16*e64**2))/nlo
    rhs64 = smax*(D2 + phi)*(bmax*(1 + 4*e64)**(t-1) + (t-1)*(1 + 2*eta0)**(t-1)*mpf(2)**(t-1)*Xi)
    abar = sqrt(rhs64)/(c0*bmin*(1 - phi)) if c0 > 0 else mpf(10)**9
    small = Kpsi*t*eps if mode == 'Hmass' else bmax*abar          # H_mass(K_psi) or Lemma 6.4
    psi = Kz*EG + flow + small                                    # (1/|S|) sum_Gamma |R'(v)|/Delta^{t-1}
    # ---- reverse Lemma 6.1(3) (pinned): eta_hat = Xi_DK/(j Delta^{t-1}), edge average
    sig = 64*sqrt(2)*sqrt((Rt + 1)*ymax)*t*eps/(q*sqrt(K0)*mpf(2)**(mpf(t)/2))
    eh = sig + 64/q*(gam*Dsum + 2*gam*D2 + smax*ZS) + 64*Kz*gam*EG/q \
         + gam*EG*(128/(theta*q**3*dp) + 32*(KL2 + KS/q**2))
    Yex = lamC + gam*(D2 + D3) + 2*gam*psi + 24*(KsB + KU + Kz)*gam*EG/q   # Y\B(u), Y_low'(v0), R'(u), R'(v0)
    # ---- Lemma 6.3(2)
    BT1 = 16*gam/(3*q)*(C52*EG + 8*zs*ZG + 8*D2); BT3 = BT1/q
    BT5 = 64*gam/(3*q)*((KS + KB)*EG + D2)
    BT21 = 8/(3*q)*eh + 8/(3*q)*Yex
    BT4 = 128*eps**2/q**2 + 16*gam*Dsum/q**2 + 32*gam*phi/q
    BR1 = 16*gam*KL2*EG/(3*q); BR2 = 16*BR1
    two_amin = 3*(bmin - 1)/(2*bmax**2)
    Btr = 2*eps/q + gam*UB/(two_amin*q**2)
    Bbar = 13*(3*BT1 + 24*BT21 + BT3 + BT4 + 3*BT5 + BR1 + BR2)
    Abar = 8*(4*bmax - 3)/9*Btr + 8*BT21 + 8*BT1 + 8*BT5      # (8/3)(|Y|/|X|) with |Y|/|X| <= (4bmax-3)/3
    Phi2 = C52*gam*EG + 8*zs*gam*ZG + 8*gam*D2
    Nerr = sqrt(4*KL2*gam*EG/3) + 4/(3*q)*(39*((KS + KB)*gam*EG + gam*D2) + gam*Dsum + gam*psi + 19*gam*D2
                                         + 292*Phi2 + 32*Yex) + mpf(16)/3*eh
    Nbar = mpf('0.5') - Nerr
    L = Nbar - 4*Bbar
    Rr = Rt**(mpf(2)/5)*Abar**(mpf(2)/5)*Bbar**(mpf(1)/5)
    side = dict(L=L > 0, e0p=e0p > 0, c0=c0 > 0, gam=gam > 0, e1=e1 > 0, bmin=bmin > 1, q=q >= mpf('0.75'),
                etap=etap < mpf('0.5'), UBinputs=all(sideL[k] for k in ('theta_ok', 'zs', 'eta1_ok', 'eps_small', 'bmin', 'lamC', 'z0', 'Sdcap', 'om1', 'bal')))
    tot = Rr - L                                                  # < 0  <=> contradiction
    if out: return tot, side, dict(Nbar=Nbar, Bbar=Bbar, Abar=Abar, Rt=Rt, eh=eh, psi=psi, abar=abar, flow=flow, Kz=Kz, gam=gam, Btr=Btr, UB=UB, sig=sig)
    return tot, side
G = dict(zsr=[mpf(10)**k for k in range(4, 34, 4)], rho=[mpf('0.25'), mpf(1)], cp=[mpf('0.5'), mpf(1), mpf(2), mpf(4)],
         c64=[mpf('0.25'), mpf(1), mpf(4)], al=[mpf('0.5'), mpf('0.7')], lam=[mpf('0.5'), mpf(1)], mu=[mpf(1)])
def best(t, eps, dp, K0, dps=40, mode='Hmass', Kpsi=mpf(1)):
    old = mp.dps; mp.dps = dps; bt = None
    try:
        zss = sorted(set([min(mpf(eps)*zsr, mpf(1)/20) for zsr in G['zsr']] + [mpf(10)**(-k) for k in range(3, 17)]))
        for zs in zss:
            for rho in G['rho']:
                for cp in G['cp']:
                    ceta = rho*cp
                    for c64 in G['c64']:
                        for al in G['al']:
                            for lam in G['lam']:
                                for mu in G['mu']:
                                    tot, side = cond(t, eps, zs, ceta, cp, c64, al, lam, mu, dp, K0, Kpsi=Kpsi, mode=mode)
                                    if all(side.values()) and (bt is None or tot < bt[0]): bt = (tot, (zs, ceta, cp, c64, al, lam, mu))
    finally: mp.dps = old
    return bt
def eps0(t, dp, K0, lo, hi=-3, it=22):
    f = lambda x: best(t, mpf(10)**x, dp, K0)
    a, b = mpf(lo), mpf(hi); r = f(a)
    if r is None or r[0] >= 0: return None
    for _ in range(it):
        m = (a + b)/2; r = f(m)
        if r is not None and r[0] < 0: a = m
        else: b = m
    return a
if __name__ == '__main__':
    a = sys.argv[1:]
    mode = 'L64' if 'L64' in a else 'Hmass'; a = [x for x in a if x != 'L64']
    dp = mpf(a[0]) if len(a) > 0 else mpf('0.5'); K0 = mpf(a[1]) if len(a) > 1 else mpf(10)**6
    Kpsi = mpf(a[2]) if len(a) > 2 else mpf(1)
    ts = [int(x) for x in a[3:]] or [10, 20, 30, 40, 60, 80, 100, 120, 150, 200]
    print(f"# mode={mode} delta'={float(dp)} K0={float(K0)} K_psi={float(Kpsi)}")
    for t in ts:
        f = lambda x: best(t, mpf(10)**x, dp, K0, mode=mode, Kpsi=Kpsi)
        lo, hi = mpf(-(0.4*t + 30)), mpf(-3); r = f(lo)
        if r is None or r[0] >= 0: print(f"t={t} no contradiction even at eps=10^{float(lo):.1f}", flush=True); continue
        for _ in range(22):
            m = (lo + hi)/2; r = f(m)
            if r is not None and r[0] < 0: lo = m
            else: hi = m
        x = lo; xq = mp.floor(lo*100)/100; r = f(xq); mp.dps = 60        # quoted point: eps0 rounded down to 0.01 dec, certified at 60 digits
        tot, side, o = cond(t, mpf(10)**xq, *r[1], dp, K0, out=True, Kpsi=Kpsi, mode=mode)
        cexp = x + log10(t) + (mpf(2)*t/3)*log10(2); lat = -(0.31*t + 7)
        print(f"t={t} eps0=10^{float(x):.3f} log10(eps0*t*2^(2t/3))={float(cexp):.3f} LATERAL=10^{lat:.2f} gain(log10 eps0 - log10 c_t^LAT)={float(x - lat):+.2f}dec "
              f"| quote 10^{float(xq):.2f}: 60-digit tot={float(tot):.3e} side={all(side.values())} params={[float(p) for p in r[1]]} | "
              + " ".join(f"{k}={float(v):.2e}" for k, v in o.items()), flush=True)
        mp.dps = 50
