from math import comb

def P(t):
    return 4*t**4 + 4*t**3 + t**2 + 3*t

def coeff_at_shift(t):
    p = [0, 3, 1, 4, 4]
    return [sum(p[j] * comb(j, i) * t**(j-i) for j in range(i, 5))
            for i in range(5)]

values = [P(i) for i in range(1, 7)]
assert values == [12, 106, 450, 1308, 3040, 6102]
assert all(v < 192 * 2**i for i, v in enumerate(values))
a, b = coeff_at_shift(6), coeff_at_shift(7)
assert [2*x-y for x, y in zip(a, b)] == [1158, 1713, 613, 84, 4]
assert 193 < 279
print("PASS: six base cases, exact shifted positive polynomial, retained constant 279")
