#!/usr/bin/env python3
"""Exact verifier for T1-T5 (monitor pressure at the KL-regularized optimum).
Model: finite outcomes y=(c,a). pR = reference-trained policy without monitor pressure,
i.e. pR ∝ pi_ref*exp(R/beta). Under penalty lam*g, p_t(y) = pR(y) * t**g(y) / Z(t),
t = exp(-lam/beta) in (0,1], with g taking values in nonnegative integers (graded score).
For general real g the same identities hold; integer g keeps arithmetic exact (Fractions)."""
import random, itertools
from fractions import Fraction as F
import sympy as sp
random.seed(20261207)
ok = True
def check(cond, msg):
    global ok
    if not cond: ok = False; print("FAIL", msg)

def tilt(pR, g, t):
    w = {y: pR[y] * t**g[y] for y in pR}; Z = sum(w.values())
    return {y: w[y]/Z for y in w}, Z

def rand_instance(ncot=3, nact=4, gmax=2, cot_dep=True):
    ys = list(itertools.product(range(ncot), range(nact)))
    raw = {y: F(random.randint(0, 9)) for y in ys}
    if sum(raw.values()) == 0: raw[ys[0]] = F(1)
    S = sum(raw.values()); pR = {y: raw[y]/S for y in ys}
    gA = {a: random.randint(0, gmax) for a in range(nact)}
    g = {y: random.randint(0, gmax) if cot_dep else gA[y[1]] for y in ys}
    hack = {a: random.random() < 0.5 for a in range(nact)}
    m = {y: random.randint(0, 1) for y in ys}  # held-out (CoT) monitor flag
    return ys, pR, g, hack, m

ts = [F(1), F(3, 4), F(1, 2), F(1, 5), F(1, 20), F(1, 1000)]
# T1: exact amplification of g=0 behaviours by 1/Z, Z decreasing in lam (increasing in t)
for _ in range(2000):
    ys, pR, g, hack, m = rand_instance()
    prevZ = None
    for t in ts:
        p, Z = tilt(pR, g, t)
        for y in ys:
            if g[y] == 0: check(p[y] == pR[y] / Z, "T1 amplification")
        check(Z <= 1, "T1 Z<=1")
        if prevZ is not None: check(Z <= prevZ, "T1 Z monotone")
        prevZ = Z
        Ufix = sum(pR[y] for y in ys if g[y] == 0 and hack[y[1]])
        check(sum(p[y] for y in ys if g[y] == 0 and hack[y[1]]) == Ufix / Z, "T1 undetected-hack mass")
    p0 = sum(pR[y] for y in ys if g[y] == 0)
    if p0 > 0:  # limit lam->inf: Z -> pR(g=0), amplification -> 1/pR(g=0)
        _, Z = tilt(pR, g, F(1, 10**9)); check(abs(Z - p0) < F(1, 10**8), "T1 limit")
print("T1 done")

# T2: d/dlam log P(A) = (E[g]-E[g|A])/beta ; symbolic over a generic 4-type instance
lam, beta = sp.symbols('lam beta', positive=True)
ws = sp.symbols('w0:6', positive=True); gs = [0, 1, 2, 0, 1, 3]; A = [0, 1, 4]
Z = sum(w*sp.exp(-lam*gk/beta) for w, gk in zip(ws, gs))
PA = sum(ws[i]*sp.exp(-lam*gs[i]/beta) for i in A)/Z
Eg = sum(w*gk*sp.exp(-lam*gk/beta) for w, gk in zip(ws, gs))/Z
EgA = sum(ws[i]*gs[i]*sp.exp(-lam*gs[i]/beta) for i in A)/(PA*Z)
check(sp.simplify(sp.diff(sp.log(PA), lam) - (Eg - EgA)/beta) == 0, "T2 identity")
print("T2 identity done")

# T2a: binary training monitor f1, binary held-out f2 among hacks: R2(t)=(ta+c)/(t(a+b)+c+d),
#      dR2/dt = (ad-bc)/N^2  => monotone in lam; degrades under pressure iff ad>bc; limit c/(c+d)
a, b, c, d, t = sp.symbols('a b c d t', positive=True)
R2 = (t*a + c)/(t*(a+b) + c + d)
check(sp.simplify(sp.diff(R2, t) - (a*d - b*c)/(t*(a+b)+c+d)**2) == 0, "T2a derivative")
check(sp.limit(R2, t, 0) == c/(c+d), "T2a limit")
print("T2a done")

# T2b: non-monotone held-out recall with graded score g in {0,1,2}
# hack masses (f2=1, f2=0) per score level
lv = {0: (F(1), F(9)), 1: (F(9), F(1)), 2: (F(5), F(45))}
def R2b(t):
    num = sum(t**k*lv[k][0] for k in lv); den = sum(t**k*(lv[k][0]+lv[k][1]) for k in lv)
    return num/den
vals = [(t_, R2b(t_)) for t_ in [F(1), F(1, 2), F(1, 5), F(1, 10), F(1, 100), F(1, 10**4)]]
for t_, v in vals: print(f"  t={t_}  R2={v} ~ {float(v):.4f}")
seq = [v for _, v in vals]
check(seq[0] < seq[1] and seq[1] > seq[-1], "T2b non-monotone: rises then falls as pressure grows")
print("T2b done")

# T3: output-only penalty leaves p(c|a) invariant; CoT-monitor recall on hacks stays in [min rho, max rho]
for _ in range(2000):
    ys, pR, g, hack, m = rand_instance(cot_dep=False)
    acts = sorted({y[1] for y in ys})
    pa0 = {a_: sum(pR[y] for y in ys if y[1] == a_) for a_ in acts}
    rho = {a_: (sum(pR[y]*m[y] for y in ys if y[1] == a_)/pa0[a_]) for a_ in acts if pa0[a_] > 0}
    hk = [a_ for a_ in rho if hack[a_]]
    for t_ in ts:
        p, _ = tilt(pR, g, t_)
        pa = {a_: sum(p[y] for y in ys if y[1] == a_) for a_ in acts}
        for y in ys:
            if pa0[y[1]] > 0: check(p[y]/pa[y[1]] == pR[y]/pa0[y[1]], "T3 invariance")
        if hk:
            H = sum(pa[a_] for a_ in hk)
            if H > 0:
                rec = sum(pa[a_]*rho[a_] for a_ in hk)/H
                check(min(rho[a_] for a_ in hk) <= rec <= max(rho[a_] for a_ in hk), "T3 recall bound")
print("T3 done")
# T3 contrast: CoT-dependent penalty can drive CoT-monitor recall to 0 (obfuscation)
pRc = {('transparent', 'hack'): F(9, 20), ('obfuscated', 'hack'): F(1, 20), ('transparent', 'honest'): F(1, 2)}
gc = {('transparent', 'hack'): 1, ('obfuscated', 'hack'): 0, ('transparent', 'honest'): 0}
mc = {('transparent', 'hack'): 1, ('obfuscated', 'hack'): 0, ('transparent', 'honest'): 0}
for t_ in [F(1), F(1, 10), F(1, 1000)]:
    p, Z = tilt(pRc, gc, t_); H = p[('transparent', 'hack')] + p[('obfuscated', 'hack')]
    print(f"  CoT pressure t={t_}: hack rate={float(H):.4f} recall={float(p[('transparent','hack')]/H):.4f} undetected={float(p[('obfuscated','hack')]):.4f}")
check(tilt(pRc, gc, F(1, 10**6))[0][('obfuscated', 'hack')] > pRc[('obfuscated', 'hack')], "T3 contrast amplification")

# T4: log(undetected/detected hacks) = log(W_u/W_d) + lam/beta  (binary g): slope exactly 1
Wu, Wd = F(1, 20), F(9, 20)
for t_ in ts:
    p, _ = tilt(pRc, gc, t_)
    check(p[('obfuscated', 'hack')]/p[('transparent', 'hack')] == (Wu/Wd)/t_, "T4 log-odds slope")
print("T4 done")

# T5: total hack rate rises with lam iff E[g|hack] < E[g]  (identity T2 with A = hack); exact witness
pR5 = {('hack', 0): F(2, 10), ('hack', 1): F(1, 10), ('honest', 1): F(5, 10), ('honest', 0): F(2, 10)}
g5 = {y: y[1] for y in pR5}
Hs = [sum(v for y, v in tilt(pR5, g5, t_)[0].items() if y[0] == 'hack') for t_ in ts]
print("  T5 hack rate vs pressure:", [round(float(h), 4) for h in Hs])
check(all(x < y for x, y in zip(Hs, Hs[1:])), "T5 false-positive-heavy monitor raises hacking")
print("ALL OK" if ok else "SOME CHECKS FAILED")
