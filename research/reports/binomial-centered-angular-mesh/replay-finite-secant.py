#!/usr/bin/env python3
"""Three fixed rate evaluations with the rational tangent certificates."""
from fractions import Fraction as Q
from functools import lru_cache
import argparse
from pathlib import Path
from subprocess import Popen, run
from tempfile import TemporaryDirectory

LOG = 2**40
VAL = 2**40
MAX_N = 54999
K = 1600
S = 4096

S56 = 2**56
S_SHIFT = 2**16
EXP_STEP = 71987259642306560

def ceildiv(n, d):
    return -((-n)//d)

def mantissa_bounds(b, d):
    # logFixedMantissa56: 20 odd terms, upward tail at most one unit.
    assert d > 0 and 0 <= 3*b <= d
    p, q = b, d
    lo = hi = 0
    for j in range(20):
        num, den = S56*p, (2*j+1)*q
        lo += num//den
        hi += ceildiv(num, den)
        p *= b*b
        q *= d*d
    return 2*lo, 2*hi+1

LOG2_LO, LOG2_HI = mantissa_bounds(1, 3)
@lru_cache(maxsize=60000)
def logpair(num, den):
    assert num > 0 and den > 0
    e = num.bit_length()-den.bit_length()
    if (num < (den << e) if e >= 0 else (num << -e) < den):
        e -= 1
    m, d = (num, den << e) if e>=0 else (num << -e, den)
    assert d <= m < 2*d
    lo, hi = mantissa_bounds(m-d, m+d)
    if e>=0:
        lo += e*LOG2_LO
        hi += e*LOG2_HI
    else:
        lo += e*LOG2_HI
        hi += e*LOG2_LO
    return lo//S_SHIFT, ceildiv(hi,S_SHIFT)

def exptable():
    # Same directed binary powering as expBinaryUpper with its
    # initial scale fixed point; memoized across the whole lattice.
    values = [S56]
    for j in range(1,32*1024+1):
        u = values[j//2]
        v = ceildiv(u*u,S56)
        if j%2:
            v = ceildiv(v*EXP_STEP,S56)
        values.append(v)
    return [ceildiv(u,S_SHIFT) for u in values]

rates=(10922,32768,57344)
roots=(Q(39,64),Q(29,32))
def targets():
    assert Q(rates[0],2**16)<=Q(1,6) and Q(rates[-1],2**16)>=Q(7,8)
    yield len(rates)
    for r,A in enumerate(rates):
        a=Q(A,2**16)
        cand=[3/roots[z]-1-a/(roots[z]**3)
              for z in range(len(roots)) if z<=r<=z+1]
        v=min(cand)*VAL**2
        yield A
        yield v.numerator//v.denominator

def generate(out):
    def write(vals):
        out.write(" ".join(map(str, vals))+"\n")
    write(targets())
    table = exptable()
    write(table)
    ln = [(0, 0)] + [logpair(j,1) for j in range(1, MAX_N+1)]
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
            # If log(c)<=u/LOG then c<=exp(-j/1024) for this j.
            return table[min(32*1024, (-u) >> 30)]
        write(mass(k) for k in range(min(h,K-1)+1))
        write([ln[h][1]])
        cap = min(h*(S//2),800*S,400*S+(640000*S+l-1)//l)
        j = 1
        while (j-1)**2 < cap:
            lam = min(j*j,cap)
            write([logpair(lam,S)[1], logpair(h*S-lam,S)[1]])
            j += 1
        l = h+1

def main():
    global S
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mesh", type=int, choices=(32,48,64), default=32)
    args = parser.parse_args()
    S = args.mesh**2
    source = Path(__file__).with_name("replay-finite-middle.cpp")
    with TemporaryDirectory() as temp:
        binary = Path(temp)/"finite-check"
        run(["c++", "-O3", "-std=c++17", "-DKL_RESERVE_TAIL", "-DKL_CUSTOM_RATES", f"-DKL_LAMBDA_SCALE={S}", str(source), "-o", str(binary)], check=True)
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
