# Peter (_65): beta=1, lam=0, pi_ref(n) ∝ 2^-n/n^2, R(n)=n log 2 on n>=1. Checks the sup is log Z' and is not attained.
import mpmath as mp
mp.mp.dps = 40
L2 = mp.polylog(2, mp.mpf(1)/2); print("Li2(1/2) =", L2, " closed form pi^2/12-(ln2)^2/2 =", mp.pi**2/12 - mp.log(2)**2/2)
c = 1/L2                                   # pi_ref(n) = c 2^-n / n^2
Zp = c*mp.zeta(2)                          # Z' = sum pi_ref e^R = c * sum 1/n^2
print("Z' =", Zp, " sup = log Z' =", mp.log(Zp))
# pi*(n) = 6/(pi^2 n^2); E_pi*[R] = (6/pi^2) log2 * sum 1/n  -> diverges (harmonic)
for N in (10, 10**3, 10**6):
    w = 6/mp.pi**2
    ER_N = w*mp.log(2)*mp.harmonic(N)
    print(f"partial E_pi*[R] up to N={N}: {mp.nstr(ER_N,8)}  (grows like log N)")
# truncations pi*_N: objective J(pi*_N) = E[R] - KL(pi*_N||pi_ref) = log Z' + log pi*({1..N})
for N in (1, 10, 100, 10**4, 10**6):
    mass = 6/mp.pi**2*(mp.zeta(2) - mp.zeta(2, N+1))
    # direct computation for small N as a cross-check
    if N <= 100:
        q = [ (1/mp.mpf(n)**2) for n in range(1, N+1)]; S = sum(q); q = [x/S for x in q]
        J = sum(q[n-1]*(n*mp.log(2) - mp.log(q[n-1]/(c*mp.mpf(2)**-n/mp.mpf(n)**2))) for n in range(1, N+1))
        print(f"N={N}: J(trunc)={mp.nstr(J,12)}  logZ'+log mass={mp.nstr(mp.log(Zp)+mp.log(mass),12)}")
    else:
        print(f"N={N}: J(trunc)=logZ'+log mass={mp.nstr(mp.log(Zp)+mp.log(mass),12)}  gap={mp.nstr(-mp.log(mass),4)}")
# bounded-above check of KL(pi*||pi_ref) <= sup r/beta - log Z' on a random finite instance with r<=rmax
import random; random.seed(1)
for _ in range(1000):
    n=8; pr=[mp.mpf(random.random()) for _ in range(n)]; s=sum(pr); pr=[x/s for x in pr]
    r=[mp.mpf(random.uniform(-5,3)) for _ in range(n)]; Z=sum(pr[i]*mp.e**r[i] for i in range(n)); ps=[pr[i]*mp.e**r[i]/Z for i in range(n)]
    KL=sum(ps[i]*mp.log(ps[i]/pr[i]) for i in range(n)); assert KL <= max(r) - mp.log(Z) + mp.mpf(10)**-30
    assert abs(KL - (sum(ps[i]*r[i] for i in range(n)) - mp.log(Z))) < mp.mpf(10)**-30
print("KL(pi*||pi_ref) = E_pi*[r]/beta - log Z' <= sup r/beta - log Z': checked on 1000 random instances")
