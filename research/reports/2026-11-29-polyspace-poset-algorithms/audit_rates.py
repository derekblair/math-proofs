"""Independent integer certificates. Run with python3 audit_rates.py."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def require(test):
    if not test:
        raise ArithmeticError("certificate failed")


def directed(arcs, n):
    # Direct arcs only, even when the free set loses a path's middle.
    w = [Q(1)]
    for s in range(1, 1 << n):
        ideals = [i for i in range(s + 1) if i & ~s == 0 and
                  all(not (i >> b & 1 and (s ^ i) >> a & 1) for a, b in arcs)]
        left = sum(w[i] for i in ideals if i != s)
        right = sum(w[s ^ i] for i in ideals if i)
        w.append(max(left, right) / ((1 << s.bit_count()) - 1))
        require(w[s] * (1 << s.bit_count()) >= 1)
    return w[-1]


def local_checks():
    edge = directed([(0, 1)], 2)
    weights = [directed([(0, 1), (2, 3), (i, j) if d else (j, i)], 4)
               for i, j, d in product(range(2), range(2, 4), range(2))]
    require(edge == Q(2, 3) and max(weights) == Q(124, 315))
    require(max(weights) / edge**2 == Q(31, 35))
    print("directed witnesses", *(str(x) for x in sorted(weights)))
    mass, minimum = [], []
    for n in range(1, 5):
        independent = {s: Q(1, 4)**s.bit_count() for s in range(1 << n)
                       if not (s & (s >> 1))}
        mass.append(sum(independent.values()))
        minimum.append(min(sum(v for s, v in independent.items() if s >> i & 1)
                           for i in range(n)) / mass[-1])
    require(mass == [Q(5, 4), Q(3, 2), Q(29, 16), Q(35, 16)])
    require(minimum == [Q(1, 5), Q(1, 6), Q(4, 29), Q(1, 7)])
    print("minimum inclusion probabilities", *(str(x) for x in minimum))


def nested():
    # Each row is a parameter's four bases, in U,A,B,C order.
    rows = {
        "M": (Q(8, 3), Q(24, 25), Q(3, 2), Q(3, 2)),
        "x": (Q(31, 35), Q(35, 36), Q(64, 9), Q(8, 3)),
        "y": (1, Q(29, 30)*Q(825, 841)*Q(49, 48), Q(16, 3), Q(8, 3)),
        "s": (1, Q(48, 49), 1, Q(8, 3)**2),
        "n": (2, Q(5, 2), 2, 2),
    }
    powers = (620, 18970, 211, 199)
    require(sum(powers) == 20000)
    for label, bases in rows.items():
        goal = Q(30893, 12500) if label == "n" else Q(1)
        lhs = goal.denominator**20000 * prod(b.numerator**p for b, p in zip(bases, powers))
        rhs = goal.numerator**20000 * prod(b.denominator**p for b, p in zip(bases, powers))
        require(lhs < rhs)
        print(label, "PASS   cross-product bits", lhs.bit_length(), rhs.bit_length(),
              "floor(10^9 * slack/RHS)", (rhs - lhs)*10**9 // rhs)


def earlier():
    c = Q(24889, 10000)
    require(Q(5, 2)**64 * Q(24, 25)**7 < c**64)
    require(Q(16, 3)**64 * Q(95, 48)**14 < c**128)
    c = Q(1239, 500)
    require(max(2**23 * Q(8, 3)**5, Q(5, 2)**23 * Q(24, 25)**5) < c**23)
    c, m = Q(24749, 10000), Q(8, 37)
    r = Q(239, 3000) - Q(4, 25)*m
    require(Q(3, 2)**25 < 2**16 and Q(24, 25)**25 * Q(36, 35)**4 < 1)
    require(2**37 * Q(8, 3)**8 < c**37)
    a, b = 111000*m, 111000*r
    require(a.denominator == b.denominator == 1)
    require(2**(111000 + 4*int(b)) * Q(3, 2)**int(a) < c**111000)
    require(Q(5, 2)**111000 * Q(24, 25)**int(a) * Q(35, 36)**int(b) < c**111000)
    require(1790959053**6 < 33*10**54 < 1790959054**6)
    require(2828**2 < 8*1000**2 < 2829**2)
    print("earlier rates and comparison brackets PASS")


if __name__ == "__main__":
    local_checks()
    nested()
    earlier()
