#!/usr/bin/env python3
"""Generate directed log/mass/exponential bounds and run the integer census."""
from decimal import Decimal as D, localcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from pathlib import Path
from subprocess import Popen, run
from tempfile import TemporaryDirectory

LOG = 2**40
VAL = 2**40
MAX_N = 54999
K = 1600
S = 4096

def ceil(v):
    return int(v.to_integral_value(rounding=ROUND_CEILING))

def floor(v):
    return int(v.to_integral_value(rounding=ROUND_FLOOR))

@lru_cache(maxsize=60000)
def logpair(v):
    if v == 1:
        return 0, 0
    rounded = v.ln()
    with localcontext() as c:
        c.rounding = ROUND_FLOOR
        low = floor(rounded.next_minus()*LOG)
        c.rounding = ROUND_CEILING
        high = ceil(rounded.next_plus()*LOG)
    return low, high

def exceil(v):
    with localcontext() as c:
        c.rounding = ROUND_CEILING
        return min(VAL, ceil(v.exp().next_plus()*VAL))

def targets():
    root_den = 10**15
    for j in range(10, 56):
        sqrt_hi = Q(isqrt((j+1)*root_den**2//64)+1, root_den)
        z = (2/sqrt_hi-1)*VAL**2
        yield z.numerator//z.denominator

def generate(out):
    def write(vals):
        out.write(" ".join(map(str, vals))+"\n")
    with localcontext() as c:
        c.prec = 45
        # Leading constants and elementary intervals.
        write(targets())
        write(exceil(-D(j)/1024) for j in range(32*1024+1))
        ln = [(0, 0)] + [logpair(D(j)) for j in range(1, MAX_N+1)]
        write(l for l, _ in ln)
        flo = [0]
        fhi = [0]
        for lo, hi in ln[1:]:
            flo.append(flo[-1]+lo)
            fhi.append(fhi[-1]+hi)
        l = 1
        while l <= MAX_N:
            h = min(MAX_N, l+l//25)
            def mass(k):
                if k == 0 or k >= l:
                    return VAL
                q = l-k
                u = (fhi[l]-flo[k]-flo[q] +
                     k*ln[k][1]+q*ln[q][1]-l*ln[l][0])
                if u >= 0:
                    return VAL
                with localcontext() as up:
                    up.rounding = ROUND_CEILING
                    return exceil(D(u)/LOG)
            write(mass(k) for k in range(min(h,K-1)+1))
            write([ln[h][1]]) # log complementary mean at lambda=0
            cap = min(h*(S//2),800*S,400*S+(640000*S+l-1)//l)
            j = 1
            while (j-1)**2 < cap:
                lam = D(min(j*j,cap))/S
                write([logpair(lam)[1], logpair(h-lam)[1]])
                j += 1
            l = h+1

def main():
    source = Path(__file__).with_suffix(".cpp")
    with TemporaryDirectory() as temp:
        binary = Path(temp)/"finite-check"
        run(["c++", "-O3", "-std=c++17", str(source), "-o", str(binary)], check=True)
        with Popen([str(binary)], stdin=-1, text=True) as proc:
            try:
                generate(proc.stdin)
                proc.stdin.close()
            except BrokenPipeError:
                if proc.poll() is None:
                    proc.wait()
                raise
        assert proc.returncode == 0, proc.returncode

if __name__ == "__main__":
    main()
