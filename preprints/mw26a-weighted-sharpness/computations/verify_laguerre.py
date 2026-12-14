#!/usr/bin/env python3
"""Exact stdlib verification of rational Laguerre obstruction certificates.

A real-rooted real polynomial satisfies P'(x)^2 - P(x) P''(x) >= 0
for every real x. Negative values therefore certify failure to split over R.
No floating point participates in this verifier.
"""
from fractions import Fraction
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
POINTS = {(13,7): Fraction(-8), (14,6): Fraction(-12),
          (16,5): Fraction(-20), (28,25): Fraction(-22,3),
          (31,4): Fraction(-23)}


def derivative(p):
    return [i*p[i] for i in range(1, len(p))]


def evaluate(p, x):
    result = 0
    for coefficient in reversed(p):
        result = result*x + coefficient
    return result


def main():
    rows = json.loads((ROOT/'witness-coeffs.json').read_text())
    certificates = []
    for row in rows:
        k, i, p = row['k'], row['i'], row['coefficients']
        d, x = len(p)-1, POINTS[k,i]
        dp = derivative(p)
        ddp = derivative(dp)
        p0, p1, p2 = [evaluate(q, x) for q in [p, dp, ddp]]
        laguerre = p1*p1 - p0*p2
        assert laguerre < 0
        # Integer-only equivalent, useful for kernel evaluation at a rational x.
        denominator = x.denominator
        v0, v1, v2 = p0*denominator**d, p1*denominator**(d-1), p2*denominator**(d-2)
        assert all(v.denominator == 1 for v in [v0,v1,v2])
        scaled = int(v1)**2-int(v0)*int(v2)
        assert scaled < 0
        assert laguerre == Fraction(scaled, denominator**(2*d-2))
        certificates.append(dict(k=k, i=i, x=str(x), degree=d,
            p=str(p0), dp=str(p1), ddp=str(p2), value=str(laguerre),
            scaled_p=int(v0), scaled_dp=int(v1), scaled_ddp=int(v2),
            scaled_laguerre=scaled, scaling_denominator=denominator**(2*d-2)))
        print(f'PASS (k,i)=({k},{i}), x={x}: P\'² − P P\'\' = {laguerre} < 0')
    (ROOT/'laguerre-certificates.json').write_text(json.dumps(certificates, indent=2)+'\n')


if __name__ == '__main__':
    main()
