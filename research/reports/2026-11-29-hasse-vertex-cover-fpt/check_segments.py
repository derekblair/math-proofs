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
from check_interpolation import check_wiring, dimensions, entries, records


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


def core_visits(core, edges):
    """Rank compatible permutations without running the tuple sweep."""
    h = len(core)
    positions = {v: i for i, v in enumerate(core)}
    trials = h**h
    visits = {}
    for order in permutations(core):
        if all((y, x) not in edges for i, x in enumerate(order) for y in order[i+1:]):
            rank = sum(positions[x] * h**i for i, x in enumerate(order))
            j = trials-1-rank
            assert 0 <= j < trials and j not in visits
            visits[j] = order
    assert visits
    return dict(sorted(visits.items()))


def extend_order(n, order, edges):
    """Insert missing labels immediately before their first strict successor."""
    extension = list(order)
    for x in range(n):
        if x not in extension:
            at = next((i for i, y in enumerate(extension) if (x, y) in edges), len(extension))
            extension.insert(at, x)
    assert sorted(extension) == list(range(n))
    assert tuple(x for x in extension if x in order) == order
    assert all(extension.index(x) < extension.index(y) for x, y in edges)


def check_visits(n, core, edges, cuts=None):
    """Compare every subtotal and tuple with the literal extension fibres."""
    visits = core_visits(core, edges)
    h = len(core)
    accepted = []
    for j in range(h**h):
        rank = h**h-1-j
        xs = tuple(core[rank // h**i % h] for i in range(h))
        if all(x != y and (y, x) not in edges for i, x in enumerate(xs) for y in xs[i+1:]):
            accepted.append((j, xs))
    assert list(visits.items()) == accepted
    fibres = Counter(tuple(v for v in p if v in core) for p in permutations(range(n))
                     if all(p.index(x) < p.index(y) for x, y in edges))
    assert set(visits.values()) == fibres.keys()
    assert h % 2 == 0
    canonical = []
    subtotal = 0
    for j, order in accepted:
        canonical.append((j, subtotal))
        pop = census(n, edges, order)
        extend_order(n, order, edges)
        coefficient = sparse(h, pop)
        term = coefficient * prod(map(factorial, pop))
        assert 0 < coefficient <= term == fibres[order]
        subtotal += term
    assert subtotal == sum(fibres.values()) < 2**(n*n+2)
    if cuts is not None:
        assert [(j, acc) for _, j, acc in cuts] == canonical
    return len(visits)


def partition(n, edges):
    cover = set()
    for x, y in sorted(edges, reverse=True):
        if x not in cover and y not in cover and not any(
                (x, z) in edges and (z, y) in edges for z in range(n)):
            cover.update((x, y))
    core = sorted(cover)
    groups = Counter(tuple(x for x in perm if x in cover) for perm in permutations(range(n))
                     if all(perm.index(x) < perm.index(y) for x, y in edges))
    return core, groups


def entry_store(bits, core, digits, pop, subtotal):
    n, h = sum(pop), len(core)
    w = n*n+2
    return {".source": bits[n+1:], ".size": [True]*n,
            "loop.core": unary_list(core), "loop.word": unary_list(digits),
            "loop.bound": [True]*(h-1), "slot.core": [True]*h,
            "slot.counts": unary_list(pop), ".work.wd": [True]*w,
            ".work.acc": word(w, subtotal)}


class Segments(flow.Machine):
    def __init__(self, n, edges, fuel=None):
        self.bits = flow.encode(n, edges)
        super().__init__(self.bits, fuel)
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
        entry = entry_store(self.bits, self.core, digits, pop, self.acc)
        assert self.contents() == {k: v for k, v in entry.items() if v}
        self.cuts.append((self.clock-self.previous, j, self.acc))
        self.previous = self.clock
        value = sparse(h, pop)
        lifted = self.groups.pop(order)
        assert value * prod(map(factorial, pop)) == lifted
        self.acc += lifted
        self.stacks[".work.out"] = word(w, value)[::-1]

    def schedule(self, body):
        expected = sum(self.groups.values())
        if not self.framed(body):
            assert self.clock == self.fuel
            return None
        assert self.contents() == {".output": flow.digits(expected)}
        assert self.acc == expected and not self.groups and self.cuts
        assert not self.observed["unitCoefficient"]
        h = len(self.core)
        assert len(self.observed["ordered"]) == h**h
        return expected, self.clock-self.previous, self.cuts


@lru_cache(None)
def controllers():
    return flow.program("pairedBody"), flow.program("adaptiveBody")


def automatic_row(name, steps):
    level = max(0, steps-1).bit_length()
    return f"Automatic {name} level {level} transitions {steps}."


def check_budgets(n, edges, program, schedule):
    """Retry from the input. No attempt is given the expected output or cuts."""
    _, last, cuts = schedule
    steps = last + sum(d for d, _, _ in cuts)
    assert steps > 0
    assert Segments(n, edges, steps-1).schedule(program) is None
    assert Segments(n, edges, steps).schedule(program) == schedule
    level = 0
    while True:
        observed = Segments(n, edges, 2**level).schedule(program)
        if observed is not None:
            assert observed == schedule and level == (steps-1).bit_length()
            return
        assert 2**level < steps
        level += 1


def check_restarts(n, edges, core, answer, last, cuts):
    """Re-enter each controller at each return with fresh stacks and no saved history."""
    bits = flow.encode(n, edges)
    h = len(core)
    positions = {v: i for i, v in enumerate(core)}
    visits = core_visits(core, edges)
    entries, outputs = [], []
    for _, j, acc in cuts:
        order = visits[j]
        pop = census(n, edges, order)
        entries.append(entry_store(bits, core, [positions[x] for x in order], pop, acc))
        outputs.append(word(n*n+2, sparse(h, pop)))
    local, _, pc, _ = flow.unary_labels(flow.program("pairedInterpolation"), "pairedInterpolation")
    for body, extra in zip(controllers(), (0, 3*h+5), strict=True):
        suffix, = flow.continuations(body, "pairedInterpolation")
        code, base, _, _ = flow.unary_labels(body, "pairedInterpolation")
        for i, entry in enumerate(entries):
            # Resume inside this call even if earlier calls are unaffordable.
            here, state = flow.resume(local, pc, entry, 255)
            end, final = flow.resume(local, pc, entry, 1024)
            assert flow.resume(code, base + here, state, 769) == (base + end, final)
            assert final[".work.acc"] == entry[".work.acc"]
            # Compute the return separately. No steps of the missing interval
            # from local tick 1024 to the return are counted or simulated.
            returned = {**entry, ".work.out": outputs[i]}
            more = i + 1 < len(entries)
            distance = cuts[i+1][0] + extra if more else last
            for spare in (-1, 0, 7):
                m = flow.Machine([], distance + spare, stop_at_grid=True)
                m.stacks.update({k: v[::-1] for k, v in returned.items()})
                halted = m.framed(suffix, start=".body")
                assert m.clock == min(distance, m.fuel)
                assert halted == (not more and spare >= 0)
                if more and spare >= 0:
                    assert m.observed["pairedInterpolation"] == [distance]
                    assert m.contents() == entries[i+1]
                else:
                    assert not m.observed["pairedInterpolation"]
                    if halted:
                        assert m.contents() == {".output": flow.digits(answer)}


def compare(n, edges):
    paired, adaptive = controllers()
    m = Segments(n, edges)
    assert 0 < len(m.core) < n
    answer, last, cuts = m.schedule(paired)
    assert check_visits(n, m.core, edges, cuts) == len(cuts)
    offset = 3*len(m.core)+5
    expected = [(t+offset, j, acc) for t, j, acc in cuts]
    check_budgets(n, edges, paired, (answer, last, cuts))
    check_budgets(n, edges, adaptive, (answer, last, expected))
    check_restarts(n, edges, m.core, answer, last, cuts)
    return answer, last, cuts


def chains(a, b):
    return {(i, j) for i in range(a+b) for j in range(i+1, a+b) if (i < a) == (j < a)}


def predictions():
    if not __debug__:
        raise RuntimeError("enable assertions for segment checks")
    check_wiring()
    divisors = {(i, j) for j in range(5) for i in range(j) if (j+1) % (i+1) == 0}
    examples = [("isolated", 3, {(0, 1)}), ("reverse", 3, {(1, 0)}),
                ("chain", 3, chains(3, 0)), ("twins", 4, {(0, 1)}),
                ("divisors", 5, divisors), ("three-two", 5, chains(3, 2)), ("three-three", 6, chains(3, 3))]
    for name, n, edges in examples:
        answer, last, cuts = compare(n, edges)
        core, groups = partition(n, edges)
        h, q = len(core), len(groups)
        assert q == len(cuts)
        paired = sum(t for t, _, _ in cuts) + last
        delta = (3*h+5)*q
        adaptive = paired + delta
        width = dimensions(h, n)[2]
        floor, rem = divmod(4*q*width**2*len(flow.encode(n, edges))**4, (n+1)**6)
        assert rem == 0 and floor >= q * 2**2422 > adaptive
        assert floor >= q * 2**(8 + 96*(2*h+1)**2) * len(flow.encode(n, edges))**4
        # Omit every cut, spending only the total ordinary budget on
        # the real program. Both executions are still in the first call.
        uncut = []
        for program, fuel in zip(controllers(), (paired, adaptive), strict=True):
            machine = flow.Machine(flow.encode(n, edges), fuel)
            assert not machine.framed(program) and machine.clock == fuel
            assert len(machine.observed["pairedInterpolation"]) == 1
            uncut.append(machine.contents())
        if q == 1:
            assert uncut[0] == uncut[1]
        details = ",".join(f"{t}/{j}/{acc}" for t, j, acc in cuts)
        yield automatic_row(name, paired)
        yield f"Segments {name} cuts {details} last {last} outside {paired}/{adaptive} count {answer}."
        visits = core_visits(core, edges)
        keys = [census(n, edges, visits[j]) for _, j, _ in cuts]
        hist = Counter(keys)
        copies = ",".join(str(hist[key]) for key in keys)
        yield (f"Clock {name} calls {q} delta {delta} floor bits {floor.bit_length()} "
               f"censuses {len(hist)} copies {copies}.")


if __name__ == "__main__":
    for line in predictions():
        print(line)
    print("Matched 19 resumed prefixes per controller and checked every return to the next call or halt.")
    print("Call durations remain unmeasured. No Lean execution.")
