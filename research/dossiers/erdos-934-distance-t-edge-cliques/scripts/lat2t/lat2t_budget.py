# CANDIDATE. Certified (mpmath, 300 digits) budget for the lateral-bipartition route, notes/LATERAL_2T.md.
# Route due to Neon (E934-14 Thm 4.2); Lemma 4.4 repairs and every constant below re-derived in LATERAL_2T.md.
# Inputs reused verbatim from the verified SQRT_FREE/TGEN_L2 framework (consts() copied from scripts/sqf/sqf_budget.py):
#   S1'-S4' at fixed theta=1/5 with eps'_v = eps + zeta_v/theta; Lemma A (K_om), Lemma B (K_L2, K_Sd, |B|, d2, d3), L1(e) (K_B),
#   #unbal <= K_U eps' Delta^t, sum_B s <= K_sB eps' Delta^t; DS(1),(3),(5),(6) with K3=44, KOUT=1000 (as in the verified scripts).
# Contradiction: LBn > UBn  (both normalised by Delta^2 |S|), see LATERAL_2T.md section 6.
from mpmath import mp, mpf, log10, sqrt
import sys
mp.dps = 300
K3 = mpf(44); KOUT = mpf(1000)
def consts(t, theta, eta1, zc, epc, eps):      # copied from scripts/sqf/sqf_budget.py (verified, VERDICT7)
    q = 1 - zc; h = mpf('0.5') - eta1
    KB = (16/q**3 + 2/q**2)/h
    KU = 2/(eta1**2*q**2)
    KsB = 2/(h*q)
    Kom = 7 + 2*(1-theta)/theta*KU + 2/(theta*q)
    c = max(mpf('0.5'), eta1/(2*theta))
    KL2 = (2*c/q**3 + eta1**2*(KsB + 2*KU)/q)/h
    KSd = 2*(1/(theta*q**3) + eta1*KU/q + KL2 + eta1*KB + eta1*KsB/q)
    Kwm = (16/q**2 + 2/q)/theta                                              # (copied, for the strict L_m cap only)
    e_up = min(mpf(1), mpf('0.5') + zc + 2*t*eps + (8 + Kwm)*epc)
    kL = sqrt(2*e_up)/(h*q**2); kL2 = 1/(theta*q**3*h) + 2*eta1/(h**2*q**2)
    KS = (1/(theta*q**2) + (mpf('0.5') + eta1)*(KsB + KU))/h                 # new: sum_B (w-|S|) <= KS eps' Delta^t   (Lemma 2.1)
    return dict(q=q, KB=KB, KU=KU, KsB=KsB, Kom=Kom, KL2=KL2, KSd=KSd, KS=KS, kL=kL, kL2=kL2)
def lamC_of(t, eps, theta, eta1):              # as in sqf_budget.py: |S| <= (3 + lamC) Delta^{t-1}
    z0 = mpf('1.01')*2*eps/(1-2*eps)**(t-1)
    C = consts(t, theta, eta1, z0, eps, eps)
    om = C['Kom']*eps; Sd = C['KSd']*eps
    return 2*2*eps + 2*Sd + 4*om/(1-z0) + KOUT*t*eps
def z0_of(t, eps):                              # zeta at the maximum root (DS(1)), as in sqf_budget.py
    return mpf('1.01')*2*eps/(1-2*eps)**(t-1)
def budget(t, eps, zs, zok, ceta, alpha=mpf('0.5'), lam=mpf(1), mu=mpf(1), theta=mpf('0.2'), eta1=None, out=False, strict=False):
    if eta1 is None: eta1 = mpf(1)/6   # created at the working precision
    t = int(t); eps = mpf(eps); zs = mpf(zs)
    eta = mpf(ceta)/t; zok = min(mpf(zok), zs); etap = eta - zok/2
    invD = 2*eps                                  # DS(1)
    nlo = 3 - 2*eps                               # |S| >= (3-2eps) Delta^{t-1}
    smax = 3 + lamC_of(t, eps, theta, eta1)
    # global averages (normalised by |S|), DS(3),(5),(6)
    phiG = (K3/zs + KOUT*t)*eps/nlo               # |S \ Gamma| / |S|
    phiok = (K3/zok + KOUT*t)*eps/nlo             # |S \ G_ok| / |S|
    ZS = (K3 + KOUT*t)*eps/nlo                    # sum_S zeta / |S|
    ZG = (K3 + KOUT*t*zs)*eps/nlo                 # sum_Gamma zeta / |S|
    Zok = (K3 + KOUT*t*zok)*eps/nlo               # sum_Gok zeta / |S|
    EG = eps + ZG/theta; Eok = eps + Zok/theta    # sum eps'_v / |S|
    CG = consts(t, theta, eta1, zs, eps + zs/theta, eps); Co = consts(t, theta, eta1, zok, eps + zok/theta, eps)
    gam = (1/(1 - invD))**(t-2)                   # (Delta/Delta')^{t-2}
    # ---- upper side: pivots u in Gamma (Lemma 4.4(1))
    X1 = gam*EG
    D2G = ZG + 2*(t-1)*eps + (1 + CG['KB'] + CG['Kom'])*EG
    beta = (mpf('0.5') + eta1)*ZG + (CG['Kom'] + 1)*EG + invD
    Ahat = mpf('0.5')*phiG + D2G + mpf('0.5')*CG['KSd']*EG + invD + mpf('0.5')*(phiG + X1)
    sig = (mpf('0.5')*CG['KSd'] + CG['KL2'])*EG + eta1*ZS
    F = 2*beta + Ahat + sig
    sig2 = (mpf('0.5') + eta1)*CG['KL2']*EG
    V = (1 + mu)*(mpf('0.5') + eta1)*F + (1 + 1/mu)*sig2 + mpf('0.25')*(phiG + X1)
    # ---- comparison C_B vs 2a-1 at v0 in G_ok (Lemma 4.4(2))
    epc = eps + zok/theta
    d3cap = 4*(t-1)*eps + 2*(epc + Co['Kom']*epc)/Co['q'] + 2*Co['KSd']*epc
    bmin = 2 - d3cap
    D3 = 4*(t-1)*eps + 2*(1 + Co['Kom'])*Eok/Co['q'] + 2*Co['KSd']*Eok
    Dbar = (t-1)*invD + (1 + Co['Kom'] + Co['KS'])*Eok/Co['q']
    Comp = (4*(D3 + 2*Co['KSd']*Eok) + 8*Dbar)/bmin
    UB = 4*(1 + lam)*V + (1 + 1/lam)*Comp
    # ---- lower side at v0 in G_ok (Lemmas 4.1-4.3)
    qo = Co['q']
    Kz = Co['KL2']/(alpha*etap)**2 + Co['KB']/((1 - alpha)*etap)
    Kkap = smax*(D2G + phiG)
    hp = (mpf('0.5') + eta)**(t-2)
    Lam = mpf(2)**(-t)*((t-1)*(2*eps + (5 + 2*Co['KU'] + 2*Kz)*Eok) + t*Co['KSd']*Eok) \
          + invD*(t-2)*hp/bmin + Kkap/bmin**2 + invD/qo + 8*(t-1)**2*hp*Eok/(theta*qo**2*bmin**2)
    LB = qo**2*(1 - phiok)*mpf(2)**(-t) - Lam
    total = UB - LB
    side = dict(theta_ok=(1-theta)*(1-zs) >= mpf('0.737'), zs=zs <= mpf(1)/20, eta1_ok=eta1 <= min(2*theta, mpf(1)/6) + mpf(10)**(-mp.dps+5),
                etap=etap > 0, eta_le=eta <= mpf('0.5'), eps_small=eps <= mpf(1)/216000, bmin=bmin >= 1, lamC=smax <= mpf('3.1'),
                phi=phiok < mpf('0.5'), LBpos=LB > 0, zok_le_zG=zok <= zs, z0=z0_of(t, eps) < zok)
    if strict:   # the SQRT_FREE per-root side conditions, imposed also at the pivot cap zs (not needed by the inputs used here)
        epG = eps + zs/theta
        side.update(Sdcap=CG['KSd']*epG <= mpf('0.05'), om1=CG['Kom']*epG <= 1,
                    bal=mpf('0.5') - eps - mpf('2.5')*epG - CG['KU']*epG - (mpf('0.5') + eta1)*(CG['kL']*sqrt(epG) + (CG['kL2'] + CG['KB'])*epG) >= 0)
    if out:
        return total, dict(UB=UB, LB=LB, V=V, Comp=Comp, Lam=Lam, main=qo**2*(1-phiok)*mpf(2)**(-t), Kz=Kz, Kkap=Kkap, side=side)
    return total, side
GRID = dict(zs=[mpf(1)/20, mpf('1e-2'), mpf('3e-3'), mpf('1e-3'), mpf('3e-4'), mpf('1e-4'), mpf('3e-5'), mpf('1e-5')],
            zokmax=[mpf('1e-3'), mpf('3e-4'), mpf('1e-4'), mpf('3e-5'), mpf('1e-5'), mpf('3e-6')],
            ceta=[mpf('0.4'), mpf('0.8'), mpf('1.2')], lam=[mpf('0.35'), mpf('0.5'), mpf('0.7'), mpf(1)],
            al=[mpf('0.5'), mpf('0.7'), mpf('0.85')], mu=[mpf('0.5'), mpf(1), mpf(2)])
def best(t, eps, strict=False, dps=30):
    """deterministic grid search (low precision) over the free parameters; returns (total, params) with all side conditions."""
    old = mp.dps; mp.dps = dps; bt = None
    try:
        zoks = sorted(set([z for z in GRID['zokmax']]))
        for zs in GRID['zs']:
            for zok in [z for z in zoks if z <= zs]:
                for ceta in GRID['ceta']:
                    for lam in GRID['lam']:
                        for al in GRID['al']:
                            for mu in GRID['mu']:
                                tot, side = budget(t, eps, zs, zok, ceta, alpha=al, lam=lam, mu=mu, strict=strict)
                                if all(side.values()) and (bt is None or tot < bt[0]): bt = (tot, (zs, zok, ceta, lam, al, mu))
    finally:
        mp.dps = old
    return bt
def certify(t, eps, prm, strict=False):
    """300-digit evaluation at fixed parameters: returns (total, all side conditions true)."""
    zs, zok, ceta, lam, al, mu = prm
    tot, side = budget(t, mpf(eps), zs, zok, ceta, alpha=al, lam=lam, mu=mu, strict=strict)
    return tot, all(side.values())
def eps0(t, strict=False, lo=None, hi=-4, it=26):
    f = lambda x: best(t, mpf(10)**x, strict)
    if lo is None: lo = -(0.4*t + 12)          # bracket must contain eps0 (t=100: about 10^-36.7)
    a, b = mpf(lo), mpf(hi)
    r = f(a)
    if r is None or r[0] >= 0: return None
    for _ in range(it):
        mid = (a + b)/2; r = f(mid)
        if r is not None and r[0] < 0: a = mid
        else: b = mid
    return a
if __name__ == '__main__':
    args = sys.argv[1:]; strict = 'strict' in args; args = [x for x in args if x != 'strict']
    for x in list(args):                          # robustness options: K3=<value>, K5x3 (DS(5) constant tripled)
        if x.startswith('K3='): K3 = mpf(x[3:]); args.remove(x)
        elif x == 'K5x3': KOUT = 3*KOUT; args.remove(x)
    print(f"# K3={float(K3)} KOUT={float(KOUT)} strict={strict}")
    if args and args[0] == 'recheck':          # recheck FILE...: re-certify every quoted point of a table log with the current side conditions
        import re
        for fn in args[1:]:
            for l in open(fn):
                m = re.match(r"t=(\d+) eps0=.* params=\[([^\]]*)\] \| quote 1e-(\d+):", l)
                if not m: continue
                t = int(m[1]); qv = int(m[3]); prm = tuple(mpf(x) for x in m[2].split(','))
                rb = best(t, mpf(10)**(-qv), strict); tq, okq = certify(t, mpf(10)**(-qv), rb[1], strict)
                print(f"{fn}: t={t} quote 1e-{qv} total={float(tq):.4e} norm={float(tq*2**t):.4f} side={okq}")
        sys.exit(0)
    if args and args[0] == 'uniform':          # uniform A B tmin tmax: c_t = 10^-(A t + B)
        A, B, t0, t1 = mpf(args[1]), mpf(args[2]), int(args[3]), int(args[4]); worst = None
        for t in range(t0, t1 + 1):
            e = mpf(10)**(-(A*t + B)); r = best(t, e, strict)
            if r is None: print(f"t={t} FAIL (no feasible params)"); continue
            tot, okc = certify(t, e, r[1], strict); norm = tot*2**t
            print(f"t={t} total={float(tot):.4e} norm(2^t*total)={float(norm):.4f} side={okc} params={[float(p) for p in r[1]]}")
            if worst is None or norm > worst[0]: worst = (norm, t)
        print(f"UNIFORM 10^-({float(A)}t+{float(B)}) for {t0}<=t<={t1}: worst normalised total {float(worst[0]):.4f} at t={worst[1]}", "(strict caps)" if strict else "")
    else:
        for t in [int(x) for x in args] or [3, 4, 5]:
            x = eps0(t, strict)
            if x is None: print(f"t={t} no eps found"); continue
            r = best(t, mpf(10)**x, strict)
            q = int(-x) + 1                       # quoted c_t: next full power of ten below eps0
            tq, okq = certify(t, mpf(10)**(-q), best(t, mpf(10)**(-q), strict)[1], strict)
            print(f"t={t} eps0=10^{float(x):.3f} params={[float(p) for p in r[1]]} | quote 1e-{q}: total={float(tq):.4e} norm={float(tq*2**t):.4f} side={okq}", "(strict caps)" if strict else "")
