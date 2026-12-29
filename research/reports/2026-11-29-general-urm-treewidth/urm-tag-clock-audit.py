"""Generate reverse-bank tags from the restored binary vertex word.

Only counter carries steer the two loops. The grouped tags, dimensions and
price formulas are external checks. Use the existing marked serial adder,
the reverse bank, the five grouped column switches and the index replay.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


bank, counter = load("reverse-bank"), load("counter-tape")
header, Head = bank.streamed.header, bank.preorder.Head


def observed_tape(free, stats, width):
    limits = (2*width+1, width, 2*width+1, width)
    class Observed(counter.Tape):
        def __init__(self):
            super().__init__()
            self.lanes = {}

        def push(self, stack, bit):
            i = self.lanes.setdefault(id(stack), len(self.lanes))
            if free[i]:
                free[i].pop()
                stats["reused"] += 1
            super().push(stack, bit)
            assert len(stack)+len(free[i]) <= limits[i]
            stats["pushes"] += 1

        def pop(self, stack):
            i = self.lanes[id(stack)]
            bit = super().pop(stack)
            free[i].append(bit)
            assert len(stack)+len(free[i]) == limits[i]
            stats["pops"] += 1
            return bit

    return Observed


def generate(head, v):
    """Read v little-endian bits once. Push each tag as two successive words."""
    meter, out = Counter(), Head()
    initial = head.cells()
    zeros, ones = (0,)*v, (1,)*v

    def read():
        bit = head.live.popleft()
        head.free.appendleft(bit)
        meter["load"] += 3
        assert head.cells() == initial
        return bit

    free, traffic = [[], [], [], []], Counter()
    observed = observed_tape(free, traffic, v)

    def step(word, up):
        with patch.object(counter, "Tape", observed):
            low, carry, gates, work = counter.execute(word, zeros if up else ones, int(up), ((),)*4)
        meter["gates"] += gates
        meter["tape"] += work
        meter["up" if up else "down"] += 1
        if up:
            assert not carry
        else:
            meter["tests"] += 1
        return low, carry

    remaining = tuple(read() for _ in range(v))
    x = zeros
    while True:
        tail, more = step(remaining, False)
        if not more:
            break
        inner, y = remaining, x
        while True:
            inner, more = step(inner, False)
            if not more:
                break
            for word in (x, y):
                for bit in word:
                    bank.streamed.push(out, bit)
                    assert out.cells() == out.moves and not out.free
            y, _ = step(y, True)
        x, _ = step(x, True)
        remaining = tail
    retained = sum(map(len, free))
    assert retained == 6*v+2 == traffic["pushes"]-traffic["reused"]
    assert traffic["pops"] == traffic["pushes"]
    return out, meter, retained


def checked(head, q, v, stats):
    live, free = header.snapshot(head)
    names, meter, retained = generate(head, v)
    assert header.snapshot(head) == (live[v:], live[:v][::-1]+free)
    grouped = bank.alloc.producer.pair_tags(q, v)
    h = q*(q+1)//2
    t = 2*v*h
    assert h == len(grouped) and names.moves == names.cells() == t
    assert bytes(names.live) == bytes(b for code in grouped for b in code)[::-1]
    inc, dec = q+h, h+2*q+1
    assert meter == Counter(load=3*v, up=inc, down=dec, tests=dec,
                            gates=5*v*(inc+dec), tape=(26*v+10)*(inc+dec))
    price = meter["load"]+meter["gates"]+meter["tape"]+meter["tests"]
    extra = price-5*v*q
    assert extra == 3*v+(31*v+11)*dec+(31*v+10)*h+(26*v+10)*q
    stats.update(meter)
    stats.update(adder=retained, words=1, vertices=q, zero=not q, stale=bool(free), pairs=h, pushes=t,
                 clock=price, extra=extra, with_writes=price+2*t)
    stats["peak"] = max(stats["peak"], t)
    return names, h


def converted(convert, *args):
    """Tap the preserved input to the width fork after it has been restored."""
    run, kept = header.fork.run, []

    def tap(mode, *xs, **kwargs):
        out = run(mode, *xs, **kwargs)
        if mode == "one":
            kept.append(Head(*out[0][0]))
        return out

    with patch.object(header.fork, "run", tap):
        result = convert(*args)
    assert len(kept) == 1
    return result, kept.pop()


def adder_capacity():
    """Keep four free sides across calls of each width, including both stops."""
    stats = Counter()

    def track(bits):
        return [b for x in bits for b in (1, x)]+[0]

    for width in range(7):
        free = [[], [], [], []]
        with patch.object(counter, "Tape", observed_tape(free, stats, width)):
            words = list(product((0, 1), repeat=width))
            for x, y, c in product(words, words, (0, 1)):
                low, carry, gates, work = counter.execute(x, y, c, ((),)*4)
                if not width:
                    assert (low, carry, gates, work) == ((), c, 0, 0)
                    assert not any(free)
                    stats["bypass"] += 1
                    continue
                assert free == [track(x), list(y), track(low[::-1]), list(low)]
                size = sum(map(len, free))
                assert size == 6*width+2 and work == 4*size+2*(width+1)
                stats["peak"] = max(stats["peak"], size)
                stats.update(calls=1, cells=size)
    assert stats["pushes"] == stats["pops"] == stats["cells"]
    assert stats["cells"]-stats["reused"] == sum(6*w+2 for w in range(1, 7))
    print("Retained adder tapes through six bits", stats)


def boundaries():
    stats = Counter()
    for q in sorted({0, 1, *(2**k+a for k in range(1, 8) for a in (-1, 0, 1))}):
        v = max(1, q.bit_length())
        for free in ((), (1, 0)*v):
            _, head = converted(header.convert, header.tag(q), (), free, (), Counter())
            checked(head, q, v, stats)
    assert stats["zero"] == 2 and stats["stale"]
    print("Binary boundaries through 129", stats)


def exercise(label, run, count, named=False):
    convert, pending, stats = header.convert, [], Counter()

    def capture(bits, *args):
        if bits.index(0)+1 == len(bits):  # The separate node tally has no tail.
            return convert(bits, *args)
        result, word = converted(convert, bits, *args)
        assert not pending
        pending.append(word)
        return result

    def supply(q, v, _stats):
        if named:
            head = pending.pop()
        elif v == max(1, q.bit_length()):
            _, head = converted(convert, header.tag(q), (), (), (), Counter())
        else:  # Generic zero-row banks can have a nonminimal endpoint width.
            assert not q
            head = Head((0,)*v)
        return checked(head, q, v, stats)

    recover, reverse, nodes = bank.streamed.recover, bank.reverse_bank, []

    def tally(head, totals):
        old = totals["count_peak"]
        totals["count_peak"] = 0
        n = recover(head, totals)
        assert not nodes
        nodes.append((n, totals["count_peak"]))
        totals["count_peak"] = max(old, totals["count_peak"])
        return n

    def profile(column, q, m, s, bits, totals, *args):
        if not nodes:  # Synthetic columns without a decomposition.
            assert not named
            return reverse(column, q, m, s, bits, totals, *args)
        n, node = nodes.pop()
        old, used = totals["five_peak"], stats["adder"]
        totals["five_peak"] = 0
        result = reverse(column, q, m, s, bits, totals, *args)
        # Retain all three groups from this same run, never add
        # maxima taken on different input files.
        joint = node+stats["adder"]-used+totals["five_peak"]
        v, ell, h = column.v, max(1, n.bit_length()), q*(q+1)//2
        expected = (n+1+max(n//2+1, ell)+2*ell + 6*v+2 +
                    h*2*v+2*len(bits)+column.src.cells()*(1+bool(h)))
        assert joint == expected
        stats.update(observed=1)
        stats["joint_peak"] = max(stats["joint_peak"], joint)
        totals["five_peak"] = max(old, totals["five_peak"])
        return result

    with patch.object(header, "convert", capture), patch.object(bank, "grouped_head", supply), \
            patch.object(bank.streamed, "recover", tally), patch.object(bank, "reverse_bank", profile):
        run()
    assert not pending and not nodes and stats["words"] == count
    assert stats["observed"] == (count if named or run is bank.normalized else 0)
    assert stats["up"] == stats["vertices"]+stats["pairs"]
    assert stats["tests"] == stats["down"] == stats["pairs"]+2*stats["vertices"]+stats["words"]
    print(label, stats)


if __name__ == "__main__":
    adder_capacity()
    boundaries()
    exercise("Synthetic tag clocks", bank.synthetic, 642)
    exercise("Zero-row tag clocks", bank.unused_edges, 20)
    exercise("Normalized tag clocks", bank.normalized, 166)
    exercise("Fixture tag clocks", lambda: bank.replay(False), 13, named=True)
    exercise("Named tag clocks", lambda: bank.replay(True), 9, named=True)
