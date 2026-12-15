"""Count canonical rows and their disjoint perfect-power classes."""
from math import gcd, isqrt


def root(n, k):
    """Floor of the positive k-th root, with exact integer bounds."""
    t = 1 << ((n.bit_length() + k - 1) // k)
    while t**k > n:
        t = ((k-1)*t + n // t**(k-1)) // k
    assert t**k <= n < (t+1)**k
    return t


def count(m):
    limit = isqrt(isqrt(m))
    sf = bytearray([1]) * (limit + 1)
    for i in range(2, isqrt(limit)+1):
        sf[i*i::i*i] = bytes(limit // (i*i))
    kernels = size = squares = 0
    for c in range(1, root(m, 5)+1):
        if sf[c]:
            top = m // c**5
            for b in range(1, isqrt(isqrt(top))+1):
                if sf[b] and gcd(c, b) == 1:
                    kernels += 1
                    a = root(top // b**4, 3)
                    size += a
                    # A square has a = c*t², since c is squarefree.
                    squares += isqrt(a // c)
    # The first two totals include m=1. Exclude it in every class.
    cubes = root(m, 3) - 1
    other_squares = squares - root(m, 6)
    # Count by maximal exponent, removing multiples in descending order.
    by_exp = [0] * m.bit_length()
    for d in reversed(range(3, len(by_exp))):
        by_exp[d] = root(m, d) - 1 - sum(by_exp[2*d::d])
    other_powers = sum(v for d, v in enumerate(by_exp) if gcd(d, 6) == 1)
    residual = size - 1 - cubes - other_squares - other_powers
    return kernels, size, cubes, other_squares, other_powers, residual


if __name__ == '__main__':
    print("exponent rows total cubes other_squares other_powers residual")
    for k in (7, 15, 23, 26, 27):
        print(k, *count(10**k), flush=True)
