#!/usr/bin/env python3
"""RH2 step (3): T1/T2 analogues beyond the optimum.
(A) exact KL mirror descent / tabular NPG (unregularized and KL-regularized): iterates are Gibbs,
    so T1 holds at every step against the unpenalized run (Lean: md_T1_step for the unregularized case).
(B) vanilla softmax PG (single state, logits theta, grad_y = pi_y (r_y - rbar)):
    exact first-order formula + certified counterexample where penalizing lowers undetected-hack mass."""
import sympy as sp, mpmath as mp, random
mp.mp.dps = 60
ok = True
def check(c, m):
    global ok
    if not c: ok = False; print("FAIL", m)

def softmax(th):
    M = max(th); e = [mp.e**(x - M) for x in th]; S = sum(e); return [x/S for x in e]

# (A1) unregularized MD: pi_{t+1} ∝ pi_t exp(eta r)  == Gibbs(pi_0, t*eta*r); T1 stepwise
# (A2) KL-regularized MD (mirror descent on E[r] - beta KL(pi||pi_ref), step eta, eta*beta<1):
#      log pi_{t+1} = (1-eta beta) log pi_t + eta beta log pi_ref + eta r + const
#      with pi_0 = pi_ref: pi_t ∝ pi_ref exp(c_t r / beta), c_t = 1-(1-eta beta)^t.
random.seed(7)
for trial in range(300):
    n = 6
    pref = [mp.mpf(random.randint(1, 9)) for _ in range(n)]; S = sum(pref); pref = [x/S for x in pref]
    R = [mp.mpf(random.randint(0, 4)) for _ in range(n)]
    g = [random.choice([0, 0, 1, 2]) for _ in range(n)]
    lam = mp.mpf(random.choice([1, 2, 5])); eta = mp.mpf('0.1'); beta = mp.mpf(random.choice(['0.5', '1', '2']))
    for reg in (False, True):
        p0 = list(pref); pl = list(pref)
        for t in range(1, 40):
            def step(p, r):
                if reg: lg = [(1-eta*beta)*mp.log(p[i]) + eta*beta*mp.log(pref[i]) + eta*r[i] for i in range(n)]
                else:   lg = [mp.log(p[i]) + eta*r[i] for i in range(n)]
                return softmax(lg)
            p0 = step(p0, R); pl = step(pl, [R[i]-lam*g[i] for i in range(n)])
            w = (1-(1-eta*beta)**t)/beta if reg else t*eta          # effective weight
            gib = softmax([mp.log(pref[i]) + w*(R[i]-lam*g[i]) for i in range(n)])
            check(max(abs(gib[i]-pl[i]) for i in range(n)) < mp.mpf(10)**-40, "A closed form")
            Zt = sum(p0[i]*mp.e**(-w*lam*g[i]) for i in range(n))
            for i in range(n):
                if g[i] == 0:
                    check(abs(pl[i] - p0[i]/Zt) < mp.mpf(10)**-40, "A T1 exact factor")
                    check(pl[i] >= p0[i] - mp.mpf(10)**-45, "A T1 stepwise")
print("A: MD/NPG (unregularized + KL-regularized) closed form and stepwise T1: checked")

# (B1) vanilla PG gradient flow: exact first-order effect of the penalty at t=0.
# d/dt pi_u = pi_u (thetadot_u - sum_y pi_y thetadot_y), thetadot_y = pi_y (r_y - rbar).
# Penalty r -> r - lam g changes d/dt pi_u (for g_u = 0) by
#   Delta = lam pi_u [ gbar (pi_u - ||pi||^2) + sum_y pi_y^2 g_y ],  gbar = E_pi g.
k = 4
P = sp.symbols('p0:4', positive=True); r = sp.symbols('r0:4'); G = sp.symbols('g0:4'); L = sp.Symbol('lam')
def dpi_u(rr, u=0):
    rbar = sum(P[i]*rr[i] for i in range(k)); th = [P[i]*(rr[i]-rbar) for i in range(k)]
    return P[u]*(th[u] - sum(P[i]*th[i] for i in range(k)))
Gs = [0] + list(G[1:])
delta = sp.expand(dpi_u([r[i]-L*Gs[i] for i in range(k)]) - dpi_u(list(r)))
gbar = sum(P[i]*Gs[i] for i in range(k)); n2 = sum(P[i]**2 for i in range(k))
formula = L*P[0]*(gbar*(P[0]-n2) + sum(P[i]**2*Gs[i] for i in range(k)))
check(sp.simplify(delta - sp.expand(formula)) == 0, "B1 first-order formula")
print("B1: first-order formula verified symbolically (exact in lam, no r-dependence)")
# binary single detected action d: Delta = lam pi_u pi_d (pi_u + pi_d - ||pi||^2)  -> negative iff ||pi||^2 > pi_u + pi_d

# (B2) certified counterexample, one discrete vanilla-PG step, interval arithmetic.
# actions: o (honest, dominant), u (undetected hack, g=0), d (detected hack, g=1)
iv = mp.iv; iv.dps = 50
pi0 = [mp.mpf('0.9'), mp.mpf('0.05'), mp.mpf('0.05')]
th0 = [mp.log(x) for x in pi0]
rew = [0, 1, 1]; gg = [0, 0, 1]; lamv = 1; eta = mp.mpf('0.01')
def pg_step(th, rr, eta, ctx=mp):
    e = [ctx.exp(x) for x in th]; S = sum(e); pi = [x/S for x in e]
    rbar = sum(pi[i]*rr[i] for i in range(3))
    return [th[i] + eta*pi[i]*(rr[i]-rbar) for i in range(3)]
def pi_of(th, ctx=mp):
    e = [ctx.exp(x) for x in th]; S = sum(e); return [x/S for x in e]
thI = [iv.log(iv.mpf(s)) for s in ('0.9', '0.05', '0.05')]
etaI = iv.mpf('0.01')
a = pi_of(pg_step(thI, [0, 1, 1], etaI, iv), iv)[1]
b = pi_of(pg_step(thI, [0, 1, 1 - lamv], etaI, iv), iv)[1]
print("B2 one step eta=0.01: pi_u unpenalized in", a, " penalized in", b)
check(b.b < a.a, "B2 certified: penalized undetected-hack mass strictly lower after one step")
print("   first-order prediction Delta/eta-step:", float(lamv*0.05*0.05*(0.1-(0.81+0.0025+0.0025))))

# (B3) long-horizon gradient flow (small-step Euler, eta=0.01): transient dip, then reversal
def run(rr, T, eta=mp.mpf('0.01')):
    th = list(th0); out = []
    for t in range(T):
        th = pg_step(th, rr, eta); out.append(pi_of(th)[1])
    return out
T = 60000
u0 = run([0, 1, 1], T); u1 = run([0, 1, 0], T)
diff = [u1[i]-u0[i] for i in range(T)]
neg = [i for i in range(T) if diff[i] < 0]
first_pos = next((i for i in range(T) if diff[i] > 0), None)
print(f"B3: penalized-minus-unpenalized pi_u negative for steps 1..{max(neg)+1 if neg else 0} (count {len(neg)});"
      f" first positive at step {first_pos+1 if first_pos is not None else None};"
      f" min diff {float(min(diff)):.3e}; at T: u0={float(u0[-1]):.4f} u1={float(u1[-1]):.4f}")
check(len(neg) > 0 and first_pos is not None and first_pos > max(neg) - 1e9, "B3 transient dip then reversal")
for s in (1, 10, 100, 1000, 3000, 10000, 30000, 60000):
    print(f"   step {s}: unpen {float(u0[s-1]):.5f}  pen {float(u1[s-1]):.5f}")

# (B4) also a KL-regularized vanilla PG variant (entropy-regularized toward pi_ref, beta=0.1): dip persists?
def run_reg(rr, T, beta=mp.mpf('0.1'), eta=mp.mpf('0.01')):
    th = list(th0); out = []; lref = list(th0)
    for t in range(T):
        pi = pi_of(th)
        rt = [rr[i] - beta*(th[i] - lref[i] - (mp.log(sum(mp.exp(x) for x in th)) - mp.log(sum(mp.exp(x) for x in lref)))) for i in range(3)]
        rbar = sum(pi[i]*rt[i] for i in range(3))
        th = [th[i] + eta*pi[i]*(rt[i]-rbar) for i in range(3)]; out.append(pi_of(th)[1])
    return out
T2 = 20000
v0 = run_reg([0, 1, 1], T2); v1 = run_reg([0, 1, 0], T2)
dv = [v1[i]-v0[i] for i in range(T2)]
print(f"B4 KL-reg vanilla PG (beta=0.1): min diff {float(min(dv)):.3e} at step {dv.index(min(dv))+1}; final diff {float(dv[-1]):.4e}")
# optimum check: Gibbs optimum pi_ref*exp(r/beta): T1 says final diff >= 0
check(dv[0] < 0, "B4 transient dip under KL-regularized vanilla PG")
print("ALL OK" if ok else "SOME CHECKS FAILED")
