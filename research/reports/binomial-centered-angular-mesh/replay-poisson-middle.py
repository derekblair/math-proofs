#!/usr/bin/env python3
"""Directed Decimal verification of uniform Poisson MGF slack."""
from decimal import Decimal as D, localcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as Q
from math import factorial, isqrt

K = 1600
TAIL = D("1e-20")
CAP = D("0.985")
def check_constants():
    assert 2 * (Q(1, 3) + Q(1, 81)) > Q(11, 16)
    assert sum(Q(5, 2)**j / factorial(j) for j in range(8)) > 12
    assert Q(12, 12**20) < Q(TAIL)
    assert Q(203, 200)**2 * (1 - Q(K, 55000)) > 1
    assert Q(203, 200) * Q(CAP) + Q(TAIL) < 1

def exp_upper(v):
    return v.exp().next_plus()

def log_upper(v):
    return D(0) if v == 1 else v.ln().next_plus()

def log_lower(v):
    return D(0) if v == 1 else v.ln().next_minus()

def ratios(a, offsets, logs_lo):
    # Offsets upper-bound k*log(1 + 1/k) - 1. It is nonpositive;
    # (1-a) is exact for the chosen terminating decimal a.
    return [exp_upper(a - 1)] + [
        exp_upper((1-a) * offsets[k] + a * logs_lo[k+1].copy_negate())
        for k in range(1, K-1)]

def row(lam, loglam, a, fac):
    if not lam:
        return [D(1)] + [D(0)]*(K-1)
    mult = exp_upper(a * loglam)
    out = [exp_upper(a * lam.copy_negate())]
    for f in fac:
        out.append(out[-1] * mult * f)
    return out

def target_lower(num, den):
    scale = 10**12
    upper = D(isqrt(num * scale**2 // den) + 1) / D(scale)
    with localcontext() as c:
        c.rounding = ROUND_FLOOR
        return D(2)/upper - 1

def prove():
    check_constants()
    worst_gap = D("Infinity")
    count = 0
    with localcontext() as c:
        c.prec = 28
        c.rounding = ROUND_CEILING
        # dyadic squared mesh from 0 to 800, clipped at the last endpoint
        axis = [D(j*j)/1024 for j in range(906)] + [D(800)]
        assert axis[-2] < 800 < D(906**2)/1024
        logs = [None] + [log_upper(t) for t in axis[1:]]
        logs_lo = [None] + [log_lower(D(j)) for j in range(1, K)]
        offsets = [None] + [D(j)*log_upper(D(j+1)/j) - 1 for j in range(1, K-1)]
        assert all(t <= 0 for t in offsets[1:])
        modes = [D(1)]
        for f in ratios(D(0), offsets, logs_lo):
            modes.append(modes[-1]*f)
        for j in range(10, 56):
            if j == 10:
                with localcontext() as floor:
                    floor.rounding = ROUND_FLOOR
                    a = D(1)/6
            else:
                a = D(j)/64
            limit = target_lower(j+1, 64)
            with localcontext() as floor:
                floor.rounding = ROUND_FLOOR
                limit *= CAP
            fac = ratios(a, offsets, logs_lo)
            prev = row(axis[0], logs[0], a, fac)
            for l, h, logh in zip(axis, axis[1:], logs[1:]):
                curr = row(h, logh, a, fac)
                first = int(l.to_integral_value(rounding=ROUND_CEILING))
                past = int(h)+1
                bound = sum(prev[:first]) + sum(modes[first:past]) + sum(curr[past:]) + TAIL
                assert bound < limit, (j, l, h, bound, limit)
                with localcontext() as floor:
                    floor.rounding = ROUND_FLOOR
                    worst_gap = min(worst_gap, limit - bound)
                count += 1
                prev = curr
        assert worst_gap > D("0.004")
    print(f"{count} boxes; gap above 0.004 after imposing 0.985 times target")

if __name__ == "__main__":
    prove()
