import sys
sys.path.insert(0, '/var/tmp/e934neon20/snap')
from mpmath import mp, mpf, log10
import cond2t3_budget as CB
import lat2t_budget as LB

mp.dps = 60

# Quoted rows from COND_2T3_PACKET.md section 3 (main run dp=0.5, K0=1e6, Kpsi=1)
rows = [
    (10, '-13.04', 1e-5, 1.0, 1.0, 0.25, 0.7, 0.5, 1.0),
    (20, '-15.61', 1e-6, 1.0, 1.0, 0.25, 0.7, 0.5, 1.0),
    (30, '-17.93', 1e-5, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0),
    (40, '-20.24', 1e-6, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0),
    (50, '-22.41', 1e-6, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0),
    (60, '-24.58', 1e-6, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0),
    (80, '-28.86', 1e-6, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0),
    (100, '-33.11', 1e-6, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0),
    (120, '-37.38', 1e-7, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0),
    (150, '-43.63', 1e-7, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0),
    (200, '-53.98', 1e-7, 2.0, 2.0, 0.25, 0.7, 0.5, 1.0),
]

print("=== Checking quoted points (dp=0.5, K0=1e6, Kpsi=1) and strict caps ===")
for t, xq, zs, ceta, cp, c64, al, lam, mu in rows:
    eps = mpf(10)**mpf(xq)
    tot, side, o = CB.cond(t, eps, zs, ceta, cp, c64, al, lam, mu, mpf('0.5'), mpf(10)**6, out=True, Kpsi=mpf(1))
    _, oL = LB.budget(t, eps, zs, zs, mpf(t)/4, alpha=mpf('0.5'), lam=lam, mu=mu, out=True, strict=True)
    sL = oL['side']
    strict_fail = {k: v for k, v in sL.items() if not v}
    # Check actual values of Sdcap, om1, bal
    epG = eps + mpf(zs)/mpf('0.2')
    CG = LB.consts(t, mpf('0.2'), mpf(1)/6, mpf(zs), epG, eps)
    sd_val = float(CG['KSd']*epG)
    om_val = float(CG['Kom']*epG)
    bal_val = float(mpf('0.5') - eps - mpf('2.5')*epG - CG['KU']*epG - (mpf('0.5')+mpf(1)/6)*(CG['kL']*mp.sqrt(epG) + (CG['kL2']+CG['KB'])*epG))
    print(f"t={t:3d} xq={xq} tot={float(tot):+.3e} all_side={all(side.values())} | strict_ok={all(sL[k] for k in ('Sdcap','om1','bal'))} "
          f"(Sdcap={sd_val:.4f}<=0.05, om1={om_val:.4f}<=1, bal={bal_val:+.4f}>=0) | fails={list(strict_fail.keys())}")
