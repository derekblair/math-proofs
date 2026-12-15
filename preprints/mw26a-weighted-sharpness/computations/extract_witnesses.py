#!/usr/bin/env python3
"""Extract exact MW26a weighted-combination coefficients with two generators.

All output coefficients are in ascending exponent order. Only Python's standard
library and the frozen source verifier are used.
"""
from pathlib import Path
import json
import math
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / 'source-attack-js'))
from verify_independent import compute_AkS_via_DL, compute_AkS_via_Tk
from sturm_jacobi_stirling import generate_A_operator, check_invariants, sturm_test_integer_prs

CASES = [(13, 7, 1, 155, 18, 16), (14, 6, 1, 370, 21, 19),
         (16, 5, 1, 600, 26, 24), (28, 25, 3, 800, 30, 28),
         (31, 4, 1, 924, 57, 55)]


def at_one(k, subset):
    """Independent scalar recurrence: D_L f(1) = (1+L) f(1)."""
    length, value = 0, 1
    for j in range(1, k + 1):
        value *= length + 1
        if j in subset:
            length += 2
        else:
            value *= length + 2
            length += 3
    return value


def main():
    uniform = generate_A_operator(max(k for k, *_ in CASES))
    rows = []
    text = ['Exact integer coefficients in ascending exponent order [t^0, ..., t^d].',
            'Reproduce: python3 extract_witnesses.py',
            'Both DL and Tk generators agree on each summand and combination.', '']
    for k, i, a, b, degree, roots in CASES:
        s1, s2 = set(range(1, i + 1)), set(range(k - i + 1, k + 1))
        p1, p2 = compute_AkS_via_DL(k, s1), compute_AkS_via_DL(k, s2)
        assert p1 == compute_AkS_via_Tk(k, s1)
        assert p2 == compute_AkS_via_Tk(k, s2)
        coeffs = [a*x + b*y for x, y in zip(p1, p2, strict=True)]
        assert len(coeffs) - 1 == degree and coeffs[-1] != 0
        assert coeffs[0] == a+b
        at1 = a*at_one(k, s1) + b*at_one(k, s2)
        assert sum(coeffs) == at1
        r = sturm_test_integer_prs(coeffs)
        assert r['real_roots'] == roots and r['sqfree_deg'] == degree
        check_invariants(k, i, uniform[k, i])
        ur = sturm_test_integer_prs(uniform[k, i])
        assert ur['simple_neg_roots']
        u1 = math.factorial(3*k-i)//(3**(k-i)*2**i*math.factorial(i)*math.factorial(k-i))
        assert sum(uniform[k, i]) == u1
        row = dict(k=k, i=i, S1=sorted(s1), S2=sorted(s2), weight1=a, weight2=b,
                   degree=degree, real_roots=roots, constant=coeffs[0], at_one=at1,
                   coefficients=coeffs, summand1=p1, summand2=p2,
                   uniform_constant=math.comb(k,i), uniform_at_one=u1,
                   uniform_simple_negative_real_roots=ur['real_roots'])
        rows.append(row)
        text.extend([f'(k,i)=({k},{i}); weights=({a},{b}); degree={degree}; real roots={roots}',
                     f'S1={sorted(s1)}; S2={sorted(s2)}',
                     f'F(0)={coeffs[0]}; F(1)={at1}',
                     f'Uniform A_{{k,i}}(0)={math.comb(k,i)}; A_{{k,i}}(1)={u1}; simple negative roots={ur["real_roots"]}',
                     repr(coeffs), ''])
    (ROOT/'witness-coeffs.json').write_text(json.dumps(rows, indent=2)+'\n')
    (ROOT/'witness-coeffs.txt').write_text('\n'.join(text))
    print('PASS: five DL/Tk witness vectors, degrees, constant terms, F(1), uniform invariants and uniform simple negative roots.')

if __name__ == '__main__':
    main()
