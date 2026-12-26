"""Predict the ordinary segments in both production controllers.

The Python interpreter stops counting inside pairedInterpolation. At
each call, reconstruct the whole incoming store from the original order
and an independent partition of the permutations. Only the output word
changes. Compare with the constant term of the full sample polynomial.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import factorial, prod

import check_flow as flow
from check_interpolation import check_wiring, entries, records


def unary_list(values):
    return [b for v in values for b in [True]*v + [False]]


def word(w, n):
    assert 0 <= n < 2**w
    return [bool(n >> i & 1) for i in range(w)]


def census(n, edges, order):
    h = len(order)
    counts = [1]*h + [0]*((h+1)**2)
    for x in set(range(n)).difference(order):
        low = max((i+1 for i, v in enumerate(order) if (v, x) in edges), default=0)
        high = min((i for i, v in enumerate(order) if (x, v) in edges), default=h)
        assert low <= high
        counts[h + (h+1)*low + h-high] += 1
    return tuple(counts)


@lru_cache(None)
def sparse(h, pop):
    allowed, _ = entries(h)

    @lru_cache(None)
    def count(i, remaining):
        if i == len(allowed):
            return int(not any(remaining))
        result = count(i+1, remaining)
        for j, v in enumerate(remaining):
            if v and allowed[i][j]:
                result += count(i, remaining[:j] + (v-1,) + remaining[j+1:])
        return result

    value = count(0, pop)
    count.cache_clear()
    assert value == records(h, pop)[0]
    return value


def partition(n, edges):
    cover = set()
    for x, y in sorted(edges, reverse=True):
        if x not in cover and y not in cover and not any(
                (x, z) in edges and (z, y) in edges for z in range(n)):
            cover.update((x, y))
    core = sorted(cover)
    assert 0 < len(core) < n
    groups = Counter(tuple(x for x in perm if x in cover) for perm in permutations(range(n))
                     if all(perm.index(x) < perm.index(y) for x, y in edges))
    return core, groups


class Segments(flow.Machine):
    def __init__(self, n, edges):
        self.bits = flow.encode(n, edges)
        super().__init__(self.bits, 4_000_000)
        self.n, self.edges = n, edges
        self.core, self.groups = partition(n, edges)
        self.cuts = []
        self.acc = self.previous = 0

    def run(self, tree):
        if tree[:2] != ("observe", "pairedInterpolation"):
            return super().run(tree)
        h, n = len(self.core), self.n
        j = len(self.observed["ordered"])-1
        rank = h**h-1-j
        digits = [rank // h**i % h for i in range(h)]
        order = tuple(self.core[x] for x in digits)
        pop = census(n, self.edges, order)
        w = n*n+2
        expected = {".source": self.bits[n+1:], ".size": [True]*n,
                    "loop.core": unary_list(self.core), "loop.word": unary_list(digits),
                    "loop.bound": [True]*(h-1), "slot.core": [True]*h,
                    "slot.counts": unary_list(pop), ".work.wd": [True]*w,
                    ".work.acc": word(w, self.acc)}
        assert self.contents() == expected
        self.cuts.append((self.clock-self.previous, j, self.acc))
        self.previous = self.clock
        value = sparse(h, pop)
        lifted = self.groups.pop(order)
        assert value * prod(map(factorial, pop)) == lifted
        self.acc += lifted
        self.stacks[".work.out"] = word(w, value)[::-1]

    def schedule(self, body):
        expected = sum(self.groups.values())
        assert self.framed(body) and self.contents() == {".output": flow.digits(expected)}
        assert self.acc == expected and not self.groups and self.cuts
        assert not self.observed["unitCoefficient"]
        h = len(self.core)
        assert len(self.observed["ordered"]) == h**h
        return expected, self.clock-self.previous, self.cuts


@lru_cache(None)
def controllers():
    return flow.program("pairedBody"), flow.program("adaptiveBody")


def compare(n, edges):
    paired, adaptive = controllers()
    m = Segments(n, edges)
    answer, last, cuts = m.schedule(paired)
    offset = 3*len(m.core)+5
    expected = [(t+offset, j, acc) for t, j, acc in cuts]
    assert Segments(n, edges).schedule(adaptive) == (answer, last, expected)
    return answer, last, cuts


def chains(a, b):
    return {(i, j) for i in range(a+b) for j in range(i+1, a+b) if (i < a) == (j < a)}


def predictions():
    if not __debug__:
        raise RuntimeError("enable assertions for segment checks")
    check_wiring()
    examples = [("isolated", 3, {(0, 1)}), ("reverse", 3, {(1, 0)}),
                ("chain", 3, chains(3, 0)), ("twins", 4, {(0, 1)}),
                ("three-two", 5, chains(3, 2)), ("three-three", 6, chains(3, 3))]
    for name, n, edges in examples:
        answer, last, cuts = compare(n, edges)
        h = len(partition(n, edges)[0])
        paired = sum(t for t, _, _ in cuts) + last
        adaptive = paired + (3*h+5)*len(cuts)
        details = ",".join(f"{t}/{j}/{acc}" for t, j, acc in cuts)
        yield f"Segments {name} cuts {details} last {last} outside {paired}/{adaptive} count {answer}."


if __name__ == "__main__":
    for line in predictions():
        print(line)
    print("Only ordinary transitions are counted. No Lean execution.")
