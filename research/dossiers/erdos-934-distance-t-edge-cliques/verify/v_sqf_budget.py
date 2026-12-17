# [VER934-7] Independent budget for SQRT_FREE.md (candidate), written from my own re-derivation of Lemmas A-D
# on top of TGEN_L2 (VERDICT6). mpmath at 330 digits. Variant flags:
#   K3, K5 (DS(3), DS(5) constants), MINE=True uses my own (equal-or-tighter, re-derived) constants where they differ
#   from the note; MINE=False implements the note's (conservative) formulas verbatim.
from mpmath import mp, mpf, sqrt, log10, floor
mp.dps = 330
TH = mpf(1)/5; ETA = mpf(1)/6; R3 = mpf('3.1')
def K(t, zc, epc, eps):
    """per-root constants, frozen at the cap zeta*=zc (q = 1-zc)"""
    q = 1 - zc; h = mpf(1)/2 - ETA
    Kwm = (16/q**2 + 2/q)/TH                                   # L1(c): theta j sum_{A'}(w-m) <= 8 sum Q+/j + sum s w
    eup = min(mpf(1), mpf(1)/2 + zc + 2*t*eps + (8 + Kwm)*epc)  # TGEN_L2 G2
    kL = sqrt(2*eup)/(h*q**2); kL2 = 1/(TH*q**3*h) + 2*ETA/(h**2*q**2)
    KB = (16/q**3 + 2/q**2)/h                                   # sum_B (w-m) <= KB eps' j Delta^{t-1}
    KU = 2/(ETA**2*q**2)                                        # #unbal <= KU eps' Delta^t
    KsB = 2/(h*q)                                               # sum_B s <= KsB eps' Delta^t
    Kom = 7 + 2*(1-TH)*KU/TH + 2/(TH*q)                         # Lemma A
    c = max(mpf(1)/2, ETA/(2*TH))
    unbf = 2                                                    # note: 2#unbal; mine: sum_B unb <= #unbal
    KL2 = (2*c/q**3 + ETA**2*(KsB + unbf*KU)/q)/h               # Lemma B3
    KSd = 2*(1/(TH*q**3) + ETA*KU/q + KL2 + ETA*KB + ETA*KsB/q) # Lemma B4
    KeP = 1 + Kom + KU + KsB + 7/((1-TH)*q)
    return dict(q=q, kL=kL, kL2=kL2, KB=KB, KU=KU, KsB=KsB, Kom=Kom, KL2=KL2, KSd=KSd, KeP=KeP)
def quant(t, eps, ep, z, C):
    Lw = C['kL']*sqrt(ep) + C['kL2']*ep
    om = C['Kom']*ep; Sd = C['KSd']*ep
    d2 = z + 2*(t-1)*eps + (1 + C['KB'])*ep + om                 # Sigma_B m >= (1-d2) Delta^t
    d3 = 4*(t-1)*eps + 2*(ep + om)/C['q'] + 2*Sd                 # |B| >= (2-d3) Delta^{t-1}
    return dict(Lw=Lw, Lm=Lw + C['KB']*ep, om=om, Sd=Sd, L2=C['KL2']*ep, U=C['KU']*ep, d2=d2, d3=d3)
def test(t):
    if t % 2 == 0: return {t: mpf(1), t+1: mpf(-1)}
    k = 12*(t-1)*mpf(4)**(-t)
    return {0: 3*(t-2)*mpf(4)**(-t), 1: -k, t-1: mpf(1), t: k, t+1: mpf(-1)}
def total(t, eps, zs, K3=mpf(44), K5=mpf(1000), MINE=False, detail=False, RHOE=6):
    eps = mpf(eps); zs = mpf(zs); iD = 2*eps; n3 = 3 - 2*eps
    phi = (K3/zs + K5*t)*eps/n3
    if phi >= mpf(1)/2: return mpf(9), {'phi': False}, None
    # max root: eps' = eps, zeta0
    z0 = mpf('1.01')*2*eps/(1-2*eps)**(t-1)
    C0 = K(t, z0, eps, eps); r0 = quant(t, eps, eps, z0, C0)
    lam = 2*iD + 2*r0['Sd'] + 4*r0['om']/(1-z0) + K5*t*eps
    zb = (K3 + K5*t*zs)*eps/(n3*(1-phi)); eb = eps + zb/TH; ec = eps + zs/TH
    C = K(t, zs, ec, eps); r = quant(t, eps, eb, zb, C); rc = quant(t, eps, ec, zs, C)
    rho = lam + r['d2'] + r['d3']; rhoc = lam + rc['d2'] + rc['d3']
    d = (t-3)*(K3 + K5*t)*eps/(n3*(1-phi))
    ex = R3*phi/(1-phi); R1 = rho + ex; Rt = R3*(rho + ex)
    R2a = rhoc*rho + R3**2*phi/(1-phi)
    R2b = (R3 if MINE else R3**2)*R2a
    X = 6 + lam; X2 = X*X
    xN = 6*mpf(-0.5)**(t-1); xB = 6*mpf(-0.5)**t; tB = mpf(1)/3 + mpf(2)/3*mpf(-0.5)**t
    b1 = r['d2'] + (C['KB'] + C['KsB'] + (1 if MINE else 2)*C['KU'])*eb + mpf('3.15')*zb
    eP = iD + C['KeP']*eb + mpf('4.15')*zb
    low_side = 2*rho + R1 + zb + mpf('1.01')*iD + 2*tB*r['Sd']
    if MINE:   # ||r||_1 <= 2 sum f+ - sum(a-tau) + |sum h^delta| + 2||h^b||_1
        rem = 2*(t-1)*eP + low_side + (2*r['Sd'] + 2*ETA*(t-1)*b1) + 2*(t-1)*b1
    else:      # note's (conservative) form
        rem = (t-1)*b1 + 2*(t-1)*eP + (2*r['Sd'] + 2*(t-1)*b1) + r['d2'] + low_side
    P1 = 2*r['Lw'] + rem; P2 = 8*r['L2'] + 2*(1 + 2*ETA)*rem
    dN = 3*rho + 4*R1; dB = mpf('6.3')*rho + 4*Rt
    lamB = r['d2'] + d + zb
    M = {0: X2, 1: 9*(1-zb) - 54*(eb + (t-1)*zb) - 18*rho - 24*R1}
    M[t-1] = xN**2 + ((1 if MINE else 2)*X2 - xN**2)*(rho + zb + d) + 2*abs(xN)*(9*P1 + dN) + 162*P2 + 36*rhoc*rho + 64*R2a
    M[t] = xB**2 + (X2 - xB**2)*lamB + (mpf(1)/2 + ETA)*(2*abs(xB)*(9*P1 + dB) + 162*P2
            + ((2*mpf('37.8')) if MINE else 4*mpf('6.3')**2)*rhoc*rho + 64*R2b)
    SN = 1 - r['d2']; SB = 1 - 2*eps - 5*eb - 2*r['U']
    M[t+1] = (xN**2*(SN - zb) + xB**2*(SB - zb))/2 - xN**2*d - xN**2*r['Lm'] - abs(xN)*(9*P1 + dN) - abs(xB)*(9*P1 + dB)
    c = test(t)
    main = sum(cj*M[j] for j, cj in c.items()); low = X2*sum(cj for cj in c.values() if cj > 0)
    rS = (1-phi)*rho + phi*R3
    G = sum(abs(cj) for cj in c.values())*(mpf('6.2') + X)*(55*iD + RHOE*rS)
    T = (1-phi)*main + phi*low + G
    side = dict(th=(1-TH)*(1-zs) >= mpf('0.737'), zs=zs <= mpf(1)/20, lam=lam <= mpf('0.1'), Sd=rc['Sd'] <= mpf('0.05'),
                bal=mpf(1)/2 - eps - mpf('2.5')*ec - rc['U'] - (mpf(1)/2 + ETA)*rc['Lm'] >= 0, om=rc['om'] <= 1,
                eps=eps <= mpf(1)/216000, main=main < 0, rho=rho <= R3, rhoc=rhoc <= R3, z0=z0 < zs, D=iD <= mpf(1)/324,
                SN=SN <= 1, phi=phi < mpf(1)/2)
    det = dict(phi=phi, lam=lam, rho=rho, rhoc=rhoc, P1=P1, P2=P2, rem=rem, Lw=r['Lw'], Sd=r['Sd'], M=M, main=main, G=G) if detail else None
    return T, side, det
def best(t, eps, kgrid=None, **kw):
    b = None
    for k in (kgrid or range(20, 200)):          # default = the note's grid zeta* = 10^{-k/20}, k = 20..199
        z = mpf(10)**(-mpf(k)/20); T, s, _ = total(t, eps, z, **kw)
        if all(s.values()) and (b is None or T < b[0]): b = (T, z)
    return b
def thresh(t, lo=-400, hi=-6, **kw):
    lo, hi = mpf(lo), mpf(hi)
    for _ in range(32):
        mid = (lo + hi)/2; b = best(t, mpf(10)**mid, **kw)
        if b is not None and b[0] < 0: lo = mid
        else: hi = mid
    return lo
