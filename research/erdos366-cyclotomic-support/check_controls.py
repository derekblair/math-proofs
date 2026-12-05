#!/usr/bin/env python3
"""Exact cyclotomic regression controls, not a proof of the open conjecture."""

from math import prod


def factors(n):
    """Prime factorization by deterministic trial division."""
    assert n >= 1
    s = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            s[p] = s.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n != 1:
        s[n] = 1
    return s


def phi(x, i, j):
    if j == 0:
        return x - 1 if i == 0 else x ** (2 ** (i - 1)) + 1
    if i == 0:
        t = x ** (3 ** (j - 1))
        return t * t + t + 1
    t = x ** (2 ** (i - 1) * 3 ** (j - 1))
    return t * t - t + 1


def val(n, p):
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def check(x, k, ell, plus):
    exp = 2 ** k * 3 ** ell
    n = x ** exp + (1 if plus else -1)
    indices = [(i, j) for i in ([k + 1] if plus else range(k + 1))
               for j in range(ell + 1)]
    assert prod(phi(x, i, j) for i, j in indices) == n
    exceptions = []
    checked = 0
    for i, j in indices:
        if i <= 1 and j == 0:
            continue
        d = 2 ** i * 3 ** j
        q = factors(phi(x, i, j))
        if j:
            assert q.get(3, 0) <= 1 and 2 not in q
        else:
            assert 3 not in q and q.get(2, 0) <= 1
        for p, vp in q.items():
            if p in (2, 3):
                continue
            assert pow(x, d, p) == 1
            assert not i or pow(x, d // 2, p) != 1
            assert not j or pow(x, d // 3, p) != 1
            assert val(n, p) == vp
            checked += 1
        if not any(p > 3 and vp % 3 for p, vp in q.items()):
            exceptions.append(d)
    return n, exceptions, checked


def main():
    controls = 0
    prime_components = 0
    observed = set()
    for plus in (False, True):
        for x in range(2, 31):
            for k, ell in ((0, 1), (1, 0), (1, 1), (2, 0)):
                n, exceptions, checked = check(x, k, ell, plus)
                controls += 1
                prime_components += checked
                for d in exceptions:
                    observed.add((x, d))
                    assert (x, d) in ((2, 6), (18, 3), (19, 6))
                    if x == 2:
                        assert (val(n, 3) == 2) if plus else (val(n, 7) == 1)
                    elif x == 18:
                        assert not plus and val(n, 17) == 1
                    else:
                        assert val(n, 5) == 1
    assert observed == {(2, 6), (18, 3), (19, 6)}
    for ell in range(2, 5):
        assert val(2 ** (3 ** ell) + 1, 19) == 1
    print(f"{controls} exact factorization controls; {prime_components} order/valuation checks; all three classical exceptions covered")


if __name__ == "__main__":
    main()
