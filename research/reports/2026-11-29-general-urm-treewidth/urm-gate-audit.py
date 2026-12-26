"""Check small residue buses exhaustively, then exercise wider DP moduli."""

from itertools import product


def wires(n, x):
    return [(x >> i) & 1 for i in range(n)]


def value(xs):
    return sum(x << i for i, x in enumerate(xs))


class Gates:
    def __init__(self):
        self.count = 0

    def xor(self, x, y):
        self.count += 1
        return x ^ y

    def both(self, x, y):
        self.count += 1
        return x & y

    def either(self, x, y):
        self.count += 1
        return x | y

    def ripple(self, xs, ys, carry=0):
        out = []
        for a, b in zip(xs, ys, strict=True):
            p = self.xor(a, b)
            out.append(self.xor(p, carry))
            carry = self.either(self.both(a, b), self.both(p, carry))
        return out, carry

    def mask(self, a, xs):
        return [self.both(a, x) for x in xs]

    def multiply(self, xs, ys):
        out = [0] * len(xs)
        for b in reversed(ys):
            twice, _ = self.ripple(out, out)
            out, _ = self.ripple(twice, self.mask(b, xs))
        return out

    def combine(self, a, b, xs, ys):
        return self.ripple(self.mask(a, xs), self.mask(b, ys))[0]


def check(n, x, y):
    xs, ys = wires(n, x), wires(n, y)
    assert value(xs) == x and value(ys) == y
    for c in (0, 1):
        g = Gates()
        zs, high = g.ripple(xs, ys, c)
        assert value(zs) + (high << n) == x + y + c and g.count == 5*n
    g = Gates()
    assert value(g.multiply(xs, ys)) == (x*y) % (1 << n) and g.count == 11*n*n
    for v, w in [(-7, -9), (-9, -7), (-7, -7)]:
        g = Gates()
        ans = g.combine(v >= w, v <= w, xs, ys)
        expect = x + y if v == w else x if v > w else y
        assert value(ans) == expect % (1 << n) and g.count == 7*n


def main():
    small = wide = 0
    for n in range(8):
        for x, y in product(range(1 << n), repeat=2):
            check(n, x, y)
            small += 1
    for m in (2, 3, 4, 5, 6, 7, 10, 15):
        n, base = (m+1)**2, 1 << (m+1)
        modulus = 1 << n
        tests = {0, 1, base, modulus-base, modulus-1, modulus//2, (modulus-1)//3}
        for x, y in product(tests, repeat=2):
            check(n, x, y)
            wide += 1
    print(f"{small} exhaustive bus pairs, {wide} wider pairs, "
          f"{2*(small+wide)} carry checks, {small+wide} products, "
          f"{3*(small+wide)} competitions")


if __name__ == "__main__":
    main()
