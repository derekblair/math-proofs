# Probe (NOT a proof). (A) hypothetical sqrt(eps) |C| bound: lam_C = K sqrt(eps)+2000eps+6eps, eta = eps'^(1/3) unchanged.
# (B) hypothetical L^2 balance eta = eps'^(1/2), with lam_C unchanged and with lam_C = K sqrt(eps)  [fixed per Neon E934-8 5.2: no global cbrt patch].
from weighted_budget import *
from mpmath import sqrt, mpf
sq=lambda x: x**mpf('0.5')
for K in (None,100,10,0):
    f=None if K is None else (lambda e,K=K: K*sqrt(e)+K_OUT*e+6*e)
    print("(A) eta=eps'^(1/3), lamC =", "current 67.5 eps^(1/3)+..." if K is None else f"{K}*sqrt(eps)+...", " eps0 = 10^%.3f"%float(threshold(lam_override=f)))
for K in (None,67.5,10,0):
    f=None if K is None else (lambda e,K=K: K*sqrt(e)+K_OUT*e+6*e)
    print("(B) eta=eps'^(1/2), lamC =", "current 67.5 eps^(1/3)+..." if K is None else f"{K}*sqrt(eps)+...", " eps0 = 10^%.3f"%float(threshold(lam_override=f,eta_fn=sq)))
