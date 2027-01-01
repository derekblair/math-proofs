"""Count signed score gates and compare complete wire values to integer arithmetic."""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path


def audit(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


gate = audit("gate")
radix = audit("radix")


class Signed(gate.Gates):
    def wins(self, x, y):
        return self.ripple(x, [self.xor(b, 1) for b in y], 1)[1]

    def maximum(self, x, y):
        take, keep = self.wins(x, y), self.wins(y, x)
        score = [self.xor(b, self.both(take, self.xor(a, b))) for a, b in zip(x, y, strict=True)]
        return score, take, keep

    def score_sum(self, x, y):
        low = self.ripple(x, y)[0]
        return self.ripple(low, gate.wires(len(x), 1 << (len(x) - 1)))[0]

    def times(self, left, right):
        return self.score_sum(left[0], right[0]), self.multiply(left[1], right[1])

    def best(self, left, right):
        score, take, keep = self.maximum(left[0], right[0])
        return score, self.combine(take, keep, left[1], right[1])


def check_pair(n, a, b, stats):
    s, bias = n + 1, 1 << n
    x, y = gate.wires(s, a + bias), gate.wires(s, b + bias)
    g = Signed()
    top, left, right = g.maximum(x, y)
    assert (left, right) == (a >= b, b >= a)
    assert gate.value(top) == max(a, b) + bias and g.count == 15*s
    out = gate.value(g.score_sum(x, y))
    assert out == (a+b+bias) % (2*bias) and g.count == 25*s
    if abs(a+b) < bias:
        assert out - bias == a+b
        stats["fitting sums"] += 1
    stats["score pairs"] += 1


def replay(program, maps, width, weights, req, ban, stats):
    """Keep the same wires through both join binds and every collection step."""
    m = len(weights)
    # All nonzero test weights have magnitude at most 2^111.
    B = 111 if any(weights.values()) else 0
    s = max(m.bit_length(), 1) + B + 1
    k = (m+1)**2
    bias, modulus = 1 << (s-1), 1 << k
    scratch, pending = Counter(), {}
    ref = radix.tables(program, maps, width, weights, req, ban, Counter())
    signed = radix.slots.evaluate(program, maps, width, weights, req, ban, Counter())

    def load(score, residue):
        assert abs(score) < bias
        return gate.wires(s, score+bias), gate.wires(k, residue % modulus)

    def read(pair):
        return gate.value(pair[0])-bias, gate.value(pair[1])

    for i, node in enumerate(program):
        children = [pending.pop(j) for j in node.children]
        raw, tab = [], {}
        g = Signed()
        if not children:
            raw.append((((radix.slots.OFF,)*width, ()), load(0, 1)))
        else:
            for keys in product(*children):
                vals = [c[key] for c, key in zip(children, keys, strict=True)]
                for out, delta, degree, sign in radix.slots.choices(
                        i, program, maps, keys, weights, req, ban, scratch):
                    acc = load(delta, sign << ((m+1)*degree))
                    for val in reversed(vals):
                        a, x = read(val)
                        b, y = read(acc)
                        acc = g.times(val, acc)
                        assert abs(a+b) < bias and read(acc) == (a+b, x*y % modulus)
                        stats["products"] += 1
                    raw.append((out, acc))
                    stats["join emissions"] += len(children) == 2
        for out, val in reversed(raw):
            if out in tab:
                a, x = read(val)
                b, y = read(tab[out])
                val = g.best(val, tab[out])
                mass = x+y if a == b else x if a > b else y
                assert read(val) == (max(a, b), mass % modulus)
                stats["ties"] += a == b
                stats["cancelled"] += a == b and mass % modulus == 0
                stats["competitions"] += 1
            tab[out] = val
        assert g.count == (len(children)*len(raw)*(10*s+11*k*k)
                           + (len(raw)-len(tab))*(15*s+7*k))
        exact = {key: (w, sum(c << ((m+1)*j) for j, c in poly.items()) % modulus)
                 for key, (w, poly) in next(signed).items()}
        assert {key: read(val) for key, val in tab.items()} == next(ref) == exact
        stats["gates"] += g.count
        stats["tables"] += 1
        stats["rows"] += len(tab)
        pending[i] = tab
    assert next(ref, None) is None and next(signed, None) is None
    stats["runs"] += 1
    return tab.get(((radix.slots.OFF,)*width, ()))


def check(edges, bags, stats):
    n = max((v for bag in bags for v in bag), default=-1) + 1
    program = radix.normalize(n, edges, bags, [None] + [0]*(len(bags)-1))
    width = max(1, max(len(x.bag) for x in program))
    maps = radix.fiber.schedule(program, width)
    signed = {e: (2**111, -2**111, 7, -9)[i % 4] for i, e in enumerate(edges)}
    feasible = [s for s in radix.slots.core.matchings(edges)
                if radix.slots.core.unique_matching(edges, s)]
    d = len(edges)+1
    for weights, req, ban in [(dict.fromkeys(edges, 0), set(), set()),
                              (signed, set(), set()), (signed, set(edges[:1]), set(edges[1:2])),
                              (signed, set(edges[:1]), set(edges[:1]))]:
        answer = replay(program, maps, width, weights, req, ban, stats)
        family = {s: sum(weights[e] for e in s) for s in feasible if req <= s and not s & ban}
        if not family:
            assert answer is None
            stats["absent"] += 1
            continue
        objective, residue = answer
        optimum = max(family.values())
        assert gate.value(objective) - (1 << (len(objective)-1)) == optimum
        counts = Counter(len(s) for s, w in family.items() if w == optimum)
        assert len(residue) == d*d
        for i in range(d):
            assert gate.value(residue[i*d:(i+1)*d]) == counts[i]
            stats["fields"] += 1
        stats["histograms"] += 1
    stats["inputs"] += 1


def main():
    stats = Counter()
    for n in range(8):
        for a, b in product(range(-(1 << n), 1 << n), repeat=2):
            check_pair(n, a, b, stats)
    for n in (8, 31, 63, 111, 127, 255):
        bias = 1 << n
        for a, b in product((-bias, 1-bias, -bias//2, -1, 0, 1, bias//2, bias-1), repeat=2):
            check_pair(n, a, b, stats)
    check([], [()], stats)
    pairs = list(combinations(range(3), 2))
    for mask in range(1 << len(pairs)):
        check([e for i, e in enumerate(pairs) if mask >> i & 1], [range(3)], stats)
    check([(0, 1), (2, 3)], [(), (0, 1), (2, 3)], stats)
    check([(0, 2), (1, 2), (0, 3), (1, 3)], [(0, 1), (0, 1, 2), (0, 1, 3)], stats)
    assert all(stats[k] for k in ("products", "join emissions", "competitions", "ties", "cancelled",
                                  "fields", "absent"))
    print(stats)


if __name__ == "__main__":
    main()
