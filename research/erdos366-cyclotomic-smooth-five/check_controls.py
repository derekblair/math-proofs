#!/usr/bin/env python3
"""Small exact controls for the larger exponent family; not a conjecture search."""

from sympy import factorint


def v(n, p):
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k


def raw_value(x, i, j):
    t = x ** (2 ** max(0, i - 1) * 5 ** (j - 1))
    return -t if i else t


def phi5(z):
    return sum(z ** h for h in range(5))


def main():
    n_checks = 0
    for x in range(2, 12):
        for i, j in ((0, 1), (1, 1), (2, 1), (3, 1), (0, 2), (1, 2)):
            d = 2 ** i * 5 ** j
            z = raw_value(x, i, j)
            n = phi5(z)
            assert v(n, 5) == int(z % 5 == 1)
            ps = factorint(n)
            assert any(p != 5 and t % 3 for p, t in ps.items())
            for p, t in ps.items():
                if p == 5:
                    continue
                assert p not in (2, 3)
                assert pow(x, d, p) == 1 and pow(x, d // 5, p) != 1
                assert i == 0 or pow(x, d // 2, p) != 1
                assert v(x ** (30 * d) - 1, p) == t
                if i:
                    assert v(x ** (15 * d // 2) + 1, p) == t
                n_checks += 1
    assert v(2 ** 100 - 1, 5) == 3 and v(2 ** 50 + 1, 5) == 3
    assert v(19**3 - 1, 127) == 1
    for k, p in enumerate((17, 257, 65537, 641), 2):
        assert list(factorint(p)) == [p] and v(2 ** (2**k) + 1, p) == 1
    for e, p in ((3, 7), (5, 31), (9, 19), (10, 41)):
        assert list(factorint(p)) == [p] and v(2**e + (1 if e >= 9 else -1), p) == 1
    print(f"60 exact Phi_5 controls, {n_checks} order/valuation checks, 11 valuation edge controls")


if __name__ == "__main__":
    main()
