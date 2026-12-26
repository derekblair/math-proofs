# Exact-rational (interval) re-certification of the uniform LATERAL_2T budget, robust params K3=132, K5=3000, strict.
# eps = 10^-(A t + B) with A=31/100 and B in {7, 15/2}; the exact irrational eps is enclosed in a rational interval
# of relative width < 1e-100, every operation is outward-rounded exact Fraction arithmetic, and every comparison
# (side conditions and total<0) must be decided with disjoint enclosures, else the t is reported AMBIGUOUS.
import sys, time
from fractions import Fraction as F
sys.path.insert(0, '/var/tmp/ver934-9'); sys.path.insert(0, '/workspace/research/E934EXACT')
import mpmath
import v_lat_budget as M        # original mpmath script (optimiser only supplies the parameter point P)
import vl_q as Q, ivq
B2 = int(sys.argv[1]); t0, t1 = int(sys.argv[2]), int(sys.argv[3])   # B2 = 2B, i.e. 14 or 15
R = dict(K3=mpmath.mpf(132), K5=mpmath.mpf(3000), strict=True)
RQ = dict(K3=ivq.mpf(132), K5=ivq.mpf(3000), strict=True)
def tofrac(x):
    m, e = mpmath.mpf(x).man_exp; return F(int(m)) * (F(2)**e if e >= 0 else F(1, 2**(-e)))
for t in range(t0, t1 + 1):
    st = time.time()
    # exponent (31 t + 50 B2)/100
    n, d = 31*t + 50*B2, 100
    e_mp = mpmath.mpf(10)**(-(mpmath.mpf(n)/d))
    r = M.opt(t, e_mp, **R)
    if r is None: print(f"t={t} NOPOINT", flush=True); continue
    P = [ivq.mpf(tofrac(x)) for x in r[1]]
    eps = ivq.ten_pow_neg(n, d)
    try:
        v, s, det = Q.total(t, eps, *P, out=True, **RQ)
        ok = s and v.hi < 0
        nl, nh = float(v.lo * 2**t), float(v.hi * 2**t)
        print(f"t={t} {'OK' if ok else 'FAIL'} side={s} norm_enclosure=[{nl:.6f},{nh:.6f}] width={float(v.width()*2**t):.2e} "
              f"P={[str(tofrac(x)) for x in r[1]][:0]} {time.time()-st:.1f}s", flush=True)
    except ivq.Ambiguous as ex:
        print(f"t={t} AMBIGUOUS {ex}", flush=True)
