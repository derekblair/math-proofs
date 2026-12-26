# [VER934-9] Independent budget for LATERAL_2T.md (my own transcription of the note's sections 3-6, re-derived by hand).
# mpmath 330 digits for certification. Per-root constants from my round-7 v_sqf_budget.K (re-derived, VERDICT7).
# Differences from the author's script: s_max fixed at 3.1 with lambda_C<=0.1 as a side condition; own optimiser.
import sys; sys.path.insert(0,'/workspace/research/E934EXACT')
from ivq import mp, mpf, sqrt, log10
import vb_q as VB
mp.dps = 330
TH = mpf(1)/5; E1 = mpf(1)/6
def KK(t, zc, eps):
    C = VB.K(t, zc, eps + zc/TH, eps); q = C['q']; h = mpf(1)/2 - E1
    C['KS'] = (1/(TH*q**2) + (mpf(1)/2 + E1)*(C['KsB'] + C['KU']))/h
    return C
def lamC(t, eps, K5):
    z0 = mpf('1.01')*2*eps/(1-2*eps)**(t-1); C = VB.K(t, z0, eps, eps)
    return 4*eps + 2*C['KSd']*eps + 4*C['Kom']*eps/(1-z0) + K5*t*eps
def total(t, eps, zG, zok, ceta, lam, al, mu, K3=mpf(44), K5=mpf(1000), strict=False, out=False):
    t = int(t); eps = mpf(eps); zG = mpf(zG); zok = mpf(zok); half = mpf(1)/2
    nlo = 3 - 2*eps; smax = mpf('3.1')
    phiG = (K3/zG + K5*t)*eps/nlo; phiok = (K3/zok + K5*t)*eps/nlo
    ZS = (K3 + K5*t)*eps/nlo; ZG = (K3 + K5*t*zG)*eps/nlo; Zok = (K3 + K5*t*zok)*eps/nlo
    EG = eps + ZG/TH; Eok = eps + Zok/TH
    cG = KK(t, zG, eps); co = KK(t, zok, eps); qo = co['q']
    # ---- Lemma 4.4(1)
    X1 = EG/(1 - 2*eps)**(t-2)
    D2 = ZG + 2*(t-1)*eps + (1 + cG['KB'] + cG['Kom'])*EG
    bet = (half + E1)*ZG + (cG['Kom'] + 1)*EG + 2*eps
    Ah = half*phiG + D2 + half*cG['KSd']*EG + 2*eps + half*(phiG + X1)
    sg = (half*cG['KSd'] + cG['KL2'])*EG + E1*ZS
    sg2 = (half + E1)*cG['KL2']*EG
    V = (1 + mu)*(half + E1)*(2*bet + Ah + sg) + (1 + 1/mu)*sg2 + (phiG + X1)/4
    # ---- Lemma 4.4(2)
    ec = eps + zok/TH; d3c = 4*(t-1)*eps + 2*(ec + co['Kom']*ec)/qo + 2*co['KSd']*ec; bmin = 2 - d3c
    D3 = 4*(t-1)*eps + 2*(1 + co['Kom'])*Eok/qo + 2*co['KSd']*Eok
    Db = 2*(t-1)*eps + (1 + co['Kom'] + co['KS'])*Eok/qo
    Comp = (4*(D3 + 2*co['KSd']*Eok) + 8*Db)/bmin
    UB = 4*(1 + lam)*V + (1 + 1/lam)*Comp
    # ---- lower side
    eta = mpf(ceta)/t; etp = eta - zok/2
    Kz = co['KL2']/(al*etp)**2 + co['KB']/((1 - al)*etp) if etp > 0 else mpf(10)**50
    hp = (half + eta)**(t-2)
    Lam = mpf(2)**(-t)*((t-1)*(2*eps + (5 + 2*co['KU'] + 2*Kz)*Eok) + t*co['KSd']*Eok) \
        + 2*eps*(t-2)*hp/bmin + smax*(D2 + phiG)/bmin**2 + 2*eps/qo + 8*(t-1)**2*hp*Eok/(TH*qo**2*bmin**2)
    LB = qo**2*(1 - phiok)*mpf(2)**(-t) - Lam
    z0 = mpf('1.01')*2*eps/(1-2*eps)**(t-1)
    side = [(1-TH)*(1-zG) >= mpf('0.737'), zG <= mpf(1)/20, etp > 0, eta <= half, eps <= mpf(1)/216000, bmin >= 1,
            lamC(t, eps, K5) <= mpf('0.1'), phiok < half, LB > 0, zok <= zG, z0 < zok]
    if strict:
        eG = eps + zG/TH
        side += [cG['KSd']*eG <= mpf('0.05'), cG['Kom']*eG <= 1,
                 half - eps - mpf('2.5')*eG - cG['KU']*eG - (half + E1)*(cG['kL']*sqrt(eG) + (cG['kL2'] + cG['KB'])*eG) >= 0]
    tot = UB - LB
    if out: return tot, all(side), dict(UB=UB, LB=LB, V=V, Comp=Comp, Lam=Lam, side=side)
    return tot, all(side)
def opt(t, eps, strict=False, K3=mpf(44), K5=mpf(1000), dps=25):
    """own optimiser: coarse log-grid then coordinate refinement; returns (total, params) feasible, or None"""
    old = mp.dps; mp.dps = dps
    try:
        f = lambda P: total(t, eps, *P, K3=K3, K5=K5, strict=strict)
        best = None
        for zG in [mpf(10)**(-k/mpf(2)) for k in range(3, 11)]:
            for zok in [mpf(10)**(-k/mpf(2)) for k in range(4, 15)]:
                if zok > zG: continue
                for ce in (mpf('0.6'), mpf('1.2'), mpf(2)):
                    P = (zG, zok, ce, mpf('0.8'), mpf('0.7'), mpf('0.6')); v, s = f(P)
                    if s and (best is None or v < best[0]): best = (v, P)
        if best is None: return None
        P = list(best[1]); v = best[0]; facs = [mpf('1.5'), mpf('1.15'), mpf('1.03')]
        for fac in facs:
            improved = True
            while improved:
                improved = False
                for i in range(6):
                    for g in (fac, 1/fac):
                        Q = P[:]; Q[i] = Q[i]*g
                        if i in (4,) and Q[i] >= 1: continue
                        vv, ss = f(tuple(Q))
                        if ss and vv < v: P, v, improved = Q, vv, True
        return v, tuple(P)
    finally:
        mp.dps = old
def cert(t, eps, P, **kw):
    v, s = total(t, mpf(eps), *P, **kw); return v, s
def eps0(t, strict=False, K3=mpf(44), K5=mpf(1000), lo=None, hi=-5, it=22):
    a = mpf(lo if lo is not None else -(0.4*t + 11)); b = mpf(hi)
    for _ in range(it):
        m = (a + b)/2; r = opt(t, mpf(10)**m, strict, K3, K5)
        if r is not None and r[0] < 0 and cert(t, mpf(10)**m, r[1], strict=strict, K3=K3, K5=K5)[0] < 0: a = m
        else: b = m
    return a
