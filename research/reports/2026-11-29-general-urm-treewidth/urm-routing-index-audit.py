"""Test count, rank and unrank gates against literal masked families.

The routed solver is replayed once per batch. Each use of a cached answer
still incurs the full logical gate count for that solver.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path

spec = spec_from_file_location("routing", Path(__file__).with_name("urm-routing-audit.py"))
routing = module_from_spec(spec)
spec.loader.exec_module(routing)
static, radix, gate = routing.static, routing.radix, routing.gate


def fiber(family, q, d, size):
    return [x for x in family if (size is None or sum(x) == size)
            and all(a <= b <= c for a, b, c in zip(q, x, d, strict=True))]


class Index(static.score.Signed):
    def __init__(self, cache, price, required, allowed, opts, stats):
        super().__init__()
        self.cache, self.price = cache, price
        self.required, self.allowed = required, allowed
        self.opts, self.stats = opts, stats
        self.m, self.d = len(required), len(required)+1
        self.order = list(range(self.m)) + ([0] if self.m else [])
        self.score = cache[required, allowed][1]
        self.probe_price = 2*self.m + price + 12*len(self.score) + 2 + 6*self.d**2 + self.d

    def solve(self, req, allow):
        self.count += self.price
        return self.cache[req, allow]

    def probe(self, q, d, size):
        before = self.count
        req = tuple(self.either(a, b) for a, b in zip(self.required, q, strict=True))
        allow = tuple(self.both(a, b) for a, b in zip(self.allowed, d, strict=True))
        live, w, bits = self.solve(req, allow)
        valid = self.both(live, self.both(self.wins(w, self.score), self.wins(self.score, w)))
        total = [0]*self.d
        for i in range(self.d):
            field = bits[i*self.d:(i+1)*self.d]
            term = self.mask(size is None or size == i, field)
            total, carry = self.ripple(total, term)
            if live:
                assert carry == 0
        out = self.mask(valid, total)
        assert self.count-before == self.probe_price
        assert gate.value(out) == len(fiber(self.opts, q, d, size))
        self.stats["probes"] += 1
        self.stats["lower optima"] += live and gate.value(w) < gate.value(self.score)
        self.stats["absent probes"] += not live
        return out

    def select(self, flag, x, y):
        return [self.xor(b, self.both(flag, self.xor(a, b))) for a, b in zip(x, y, strict=True)]

    def navigate(self, q, d, size, *, index=None, target=None):
        """An index runs unranking. A matching runs ranking from the same start."""
        assert (index is None) != (target is None)
        before = self.count
        live, score, _ = self.solve(self.required, self.allowed)
        assert live and score == self.score
        rank = target is not None
        suffix = []
        if not rank:
            residual = gate.wires(self.d, index)
        for e in self.order:
            yes, no = list(q), list(d)
            yes[e], no[e] = 1, 0
            n = self.probe(q, no, size)
            if rank:
                take = target[e]
                suffix.append(self.mask(take, n))
            else:
                diff, take = self.ripple(residual, [self.xor(b, 1) for b in n], 1)
                old = gate.value(residual)
                residual = self.select(take, diff, residual)
                assert take == (old >= gate.value(n))
                assert gate.value(residual) == old-take*gate.value(n)
            q = self.select(take, yes, q)
            d = self.select(take, d, no)
        if rank:
            out = [0]*self.d
            for term in reversed(suffix):
                out, carry = self.ripple(term, out)
                assert carry == 0
            assert tuple(q) == target
        else:
            assert gate.value(residual) == 0
        step = self.probe_price + 6*self.m + (6 if rank else 9)*self.d
        assert self.count-before == self.price + len(self.order)*step
        self.stats["rank gates" if rank else "unrank gates"] += self.count-before
        self.stats["decisions"] += len(self.order)
        return gate.value(out) if rank else tuple(q)

    def check(self, masks):
        for q, d in masks:
            for size in [None, *range(self.d+1)]:
                ordered = sorted(fiber(self.opts, q, d, size))
                assert gate.value(self.probe(q, d, size)) == len(ordered)
                self.stats["fibers"] += 1
                self.stats["out of range"] += size == self.d
                for i, target in enumerate(ordered):
                    found = self.navigate(q, d, size, index=i)
                    assert found == target and self.navigate(q, d, size, target=found) == i
                    self.stats["round trips"] += 1


def check(edges, bags, stats):
    n = max((v for bag in bags for v in bag), default=-1) + 1
    tree = radix.normalize(n, edges, bags, [None] + [0]*(len(bags)-1))
    width = max(1, max(len(x.bag) for x in tree))
    maps = radix.fiber.schedule(tree, width)
    m = len(edges)
    s = max(m.bit_length(), 1) + 8
    graph, tables = static.compile_tree(tree, maps, width, edges, s, Counter())
    root, = tables[-1].values()
    tape = routing.assemble(graph, root, m, s)
    bias = 1 << (s-1)
    masks = list(product(product(range(2), repeat=m), repeat=2))
    weights = [[0]*m, [128, -128, 7, -9][:m]]
    batch = [[bit for i in range(m) for bit in
              (req[i], allow[i], *gate.wires(s, bias+w[i]))]
             for w in weights for req, allow in masks]
    router = routing.Router(s, m, batch)
    live, score, residue = router.unpack(router.run(tape, len(graph.blocks))[-1])
    families = [tuple(int(e in x) for e in edges) for x in radix.slots.core.matchings(edges)
                if radix.slots.core.unique_matching(edges, x)]
    stats["programs"] += 1
    stats["routed answers"] += len(batch)
    for offset, w in enumerate(weights):
        cache = {}
        for j, mask in enumerate(masks):
            i = offset*len(masks)+j
            cache[mask] = (live >> i) & 1, [(x >> i) & 1 for x in score], [(x >> i) & 1 for x in residue]
        for (req, allow), (present, objective, hist) in cache.items():
            feasible = {x: sum(a*b for a, b in zip(w, x, strict=True))
                        for x in fiber(families, req, allow, None)}
            assert present == bool(feasible)
            if not present:
                continue
            best = max(feasible.values())
            opts = [x for x, value in feasible.items() if value == best]
            assert gate.value(objective)-bias == best
            assert gate.value(hist) == sum(1 << ((m+1)*sum(x)) for x in opts)
            stats["initial optima"] += 1
            Index(cache, router.count, req, allow, opts, stats).check(masks)


def main():
    stats = Counter()
    check([], [()], stats)
    pairs = list(combinations(range(3), 2))
    for mask in range(1 << len(pairs)):
        check([e for i, e in enumerate(pairs) if mask >> i & 1], [range(3)], stats)
    check([(0, 1), (0, 2), (0, 3)], [range(4)], stats)
    check([(0, 1), (2, 3)], [(), (0, 1), (2, 3)], stats)
    check([(0, 2), (1, 2), (0, 3), (1, 3)], [(0, 1), (0, 1, 2), (0, 1, 3)], stats)
    assert stats["probes"] == stats["fibers"] + stats["decisions"]
    assert all(stats[k] for k in ("round trips", "lower optima", "absent probes", "out of range"))
    print(stats)


if __name__ == "__main__":
    main()
