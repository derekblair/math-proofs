#!/usr/bin/env python3
"""Exact controls for the composite CRT jet derandomization. Python stdlib only."""
from itertools import combinations, product
from math import isqrt, prod


def primes_below(n):
    return [p for p in range(2, n)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def nonresidues():
    tested = 0
    for p in primes_below(3000):
        if p == 2:
            continue
        for q in (2, 3, 5):
            if (p - 1) % q:
                continue
            m = isqrt(p) + 1
            assert any(pow(a % p, (p - 1) // q, p) != 1
                       for a in range(-m, m + 1) if a % p)
            tested += 1
    return tested


def good_subsets():
    target, pool = 55, (2, 3, 5, 7, 11, 13, 17)
    subsets = [s for k in range(len(pool) + 1) for s in combinations(pool, k)]
    bands = [s for s in subsets if target <= prod(s) <= max(pool) * target]
    checked = 0
    for bad in subsets:
        if prod(bad) * target > prod(pool):
            continue
        assert any(set(bad).isdisjoint(s) for s in bands), bad
        checked += 1
    return checked, len(bands)


def jet_checks():
    integral, indices = 0, 0
    for ps in ((2, 3), (2, 5), (3, 5), (2, 3, 5), (3, 5, 7), (2, 3, 5, 7)):
        Q = prod(ps)
        for x in range(-Q, Q + 1):
            for p in ps:
                a = x % p
                assert (x - a) % p == 0
                assert (x*x - 2*a*x + a*a) % (p*p) == 0
            integral += 1
        if Q == 6:
            # Enumerate the exact subgroup mod Q² of E_2 intersection E_3.
            # For each tuple, the first homogeneous coordinate u is arbitrary.
            # The local conditions are p | v-au and p² | w-2av+a²u.
            # All 6 choices of common residue a lift all compatible local
            # choices (a mod 2,a mod 3). Count literal triples, not a determinant.
            for a in range(Q):
                s = sum(all((v - a*u) % p == 0 and
                            (w - 2*a*v + a*a*u) % (p*p) == 0 for p in ps)
                        for u, v, w in product(range(Q*Q), repeat=3))
                assert s * Q**3 == (Q*Q)**3, (a, s)
                indices += 1
    return integral, indices


if __name__ == "__main__":
    a = nonresidues()
    b, c = good_subsets()
    d, e = jet_checks()
    assert (a, b, c, d, e) == (739, 106, 47, 758, 6)
    print(f"nonresidue checks={a}; bad-prime patterns={b}; subset bands={c}; "
          f"integral jet memberships={d}; literal combined indices={e}")
