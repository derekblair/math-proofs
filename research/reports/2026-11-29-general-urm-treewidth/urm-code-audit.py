"""Generate rank codes from words and compare with gaps and merged chains.

Check the masked odometer against the Cartesian product before filtering.
The gap and chain references visit only valid extensions.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


score, reindex, mirror = map(load, ("score", "reindex", "transition"))
wires, value = score.gate.wires, score.gate.value


def bank(p, d):
    g = score.Signed()
    zero = word = [0]*(d+1)
    result = []
    for _ in range(p+1):
        result.append(word)
        word, overflow = g.ripple(word, zero, 1)
        assert not overflow
    assert list(map(value, result)) == list(range(p+1)) and value(word) == p+1
    assert g.count == 5*(d+1)*(p+1)
    return result, g.count


def products(layout, words):
    if not layout:
        yield ()
    elif not layout[0]:
        yield from products(layout[1:], words)
    else:
        for word in words:
            for tail in products(layout[1:], words):
                yield (word, *tail)


def equal_word(g, x, y):
    different = 0
    for a, b in zip(x, y, strict=True):
        different = g.either(different, g.xor(a, b))
    return g.xor(different, 1)


def pin_count(g, layout, d):
    zero = count = [0]*d
    for on in reversed(layout):
        count, overflow = g.ripple(count, zero, on)
        assert not overflow
    return count


def advance(g, layout, bound, row):
    """Run every cell even after a less significant digit absorbs the carry."""
    zero = [0]*len(bound)
    carry, result = 1, []
    for on, word in zip(reversed(layout), reversed(row), strict=True):
        full = equal_word(g, word, bound)
        inc = g.both(on, carry)
        reset = g.both(inc, full)
        carry = g.either(reset, g.both(carry, g.xor(on, 1)))
        bumped, overflow = g.ripple(word, zero, inc)
        assert not overflow or reset
        result.append([g.xor(x, g.both(reset, g.xor(z, x)))
                       for x, z in zip(bumped, zero, strict=True)])
    return carry, tuple(reversed(result))


def odometer(g, layout, d):
    h = len(layout)
    bound = pin_count(g, layout, d)
    assert value(bound) == sum(layout) and g.count == 5*h*d
    row = start = tuple([0]*d for _ in layout)
    while True:
        yield row
        before = g.count
        done, row = advance(g, layout, bound, row)
        assert g.count-before == h*(10*d+6)
        if done:
            assert row == start
            return


def pad(layout, d, words):
    source = iter(words)
    row = tuple(next(source)[:d] if on else [0]*d for on in layout)
    assert next(source, None) is None
    return row


def proposals(layout, alphabet, d, g):
    reference = products(layout, alphabet)
    for row, words in zip(odometer(g, layout, d), reference, strict=True):
        assert row == pad(layout, d, words)
        yield row


def receive(layout, d, tape):
    """Stop at the first false marker without a record count."""
    start = 0
    while tape[start]:
        start += 1
        recovered = []
        for on in layout:
            word = list(tape[start:start+d])
            assert len(word) == d
            start += d
            if on:
                recovered.append(word+[0])
            else:
                assert not any(word)
        yield tuple(recovered)
    return start+1


def transport(layout, d, rows, stats, kind, suffix=bytes([1, 1, 0, 1, 0, 1])):
    """Frame either stream, then check the exact read position and suffix."""
    tape = bytearray()
    count = 0
    for row in rows:
        tape.append(1)
        for on, digit in zip(layout, row, strict=True):
            assert len(digit) == d and (on or not any(digit))
            tape.extend(digit)
        count += 1
    tape.append(0)
    written = len(tape)
    assert written == count*(len(layout)*d+1)+1
    tape.extend(suffix)
    start = yield from receive(layout, d, tape)
    assert start == written and tape[start:] == suffix
    stats[kind+" writes"] += written
    stats[kind+" reads"] += start
    stats["writes"] += written
    stats["reads"] += start
    stats[kind+" padded positions"] += count*layout.count(False)


def density(g, d, words):
    counts, price = reindex.circuit(d, [w[:d] for w in words], [1]*len(words))
    ok = 1
    for count, word in zip(counts, words, strict=True):
        ok = g.both(ok, equal_word(g, wires(d+1, count), word))
    return ok, price


def restriction(g, d, old, new):
    assert len(old) == len(new)
    passed = 1
    for i, x in enumerate(old):
        row = 1
        for j, y in enumerate(old):
            before = g.wins(wires(d, max(y, 0)), wires(d, max(x, 0)))
            masked = g.both(int(x >= 0), g.both(int(y >= 0), before))
            after = g.wins([0]+new[j][:d], [0]+new[i][:d])
            row = g.both(row, g.xor(g.xor(masked, after), 1))
        passed = g.both(passed, row)
    return passed


def compatible(g, left, right):
    ok = 1
    for (x, a), (y, b) in zip(left, right, strict=True):
        mismatch = g.xor(int(x >= 0), int(y >= 0))
        ok = g.both(ok, g.xor(g.either(mismatch, g.both(a, b)), 1))
    return ok


def fixed_price(p, d):
    return p*(p*(11*d+6)+2*d+4)


def side_price(l, d):
    return l*(l*(12*d+11)+1)


def limit(b, d):
    p = 7*b+1
    return 5*p*d+p*(10*d+6)+5*b+fixed_price(p, d)+2*side_price(p, d)+3


def gap_codes(left):
    bag, edges = left
    active = [r for r, _ in bag if r >= 0]
    old = active+[r for _, _, r, _ in edges]
    levels = sorted(set(old))
    for gap in range(2*len(levels)+1):
        ranks = [2*levels.index(r)+1 for r in old]
        ranks.insert(len(active), gap)
        yield tuple(sum(y < x for y in ranks) for x in ranks)


def sweep(left, right, stats):
    bag, edges = left
    b, m = len(bag), len(edges)
    live = [r >= 0 for r, _ in bag]
    shared = sum(live)
    extra = 1 if right is None else len(right[1])
    layout = live+[True]*(m+extra)
    p, d = sum(layout), (7*b+1).bit_length()
    assert p < 2**d

    def old(row):
        # At a join both restrictions use the left activity mask.
        xs = [r for (r, _), on in zip(row[0], live, strict=True) if on]
        xs.extend(r for _, _, r, _ in row[1])
        assert all(-1 <= x < 2**d for x in xs)
        return xs

    lhs = old(left)
    price = fixed_price(p, d)+side_price(len(lhs), d)
    if right is None:
        price += 1
        reference = list(gap_codes(left))
        kind = "insert"
    else:
        rhs = old(right)
        price += 5*b+side_price(len(rhs), d)+3
        reference = list(mirror.all_codes(left, right))
        kind = "join"
    alphabet, bank_cost = bank(p, d)
    clock = score.Signed()
    charge = 0
    accepted = []
    raw = 0
    previous = None
    reads, writes = stats["reads"], stats["writes"]
    rows = proposals(layout, alphabet, d, clock)
    received = transport(layout, d, rows, stats, "raw")
    for words, original in zip(received, products(layout, alphabet), strict=True):
        assert words == original
        raw += 1
        code = tuple(map(value, words))
        stream = iter(code)
        padded = tuple(next(stream) if on else 0 for on in layout)
        assert previous is None or previous < padded
        previous = padded
        g = score.Signed()
        fixed, counters = density(g, d, words)
        assert fixed == all(x == sum(y < x for y in code) for x in code)
        if right is None:
            l = restriction(g, d, lhs, words[:shared]+words[shared+1:])
            passed = g.both(fixed, l)
        else:
            fit = compatible(g, bag, right[0])
            l = restriction(g, d, lhs, words[:shared+m])
            r = restriction(g, d, rhs, words[:shared]+words[shared+m:])
            passed = g.both(fit, g.both(fixed, g.both(l, r)))
            stats["incompatible"] += not fit
        assert g.count+counters == price
        charge += g.count+counters
        if passed:
            accepted.append(words)
        stats["nonfixed"] += not fixed
    assert raw == (p+1)**p
    compact = (pad(layout, d, words) for words in accepted)
    recovered = list(transport(layout, d, compact, stats, "compact"))
    assert recovered == accepted and len(recovered) <= raw
    actual = [tuple(map(value, words)) for words in recovered]
    assert actual == sorted(reference) and len(set(actual)) == len(actual)
    h = len(layout)
    bits = (raw+len(actual))*(h*d+1)+2
    assert stats["reads"]-reads == stats["writes"]-writes == bits
    assert bits <= 2*raw*((7*b+1)*d+2)
    assert clock.count == 5*h*d+raw*h*(10*d+6)
    charge += clock.count
    assert charge == 5*h*d+raw*(h*(10*d+6)+price) <= raw*limit(b, d)
    stats[kind+" sweeps"] += 1
    stats["empty pin sets"] += not p
    stats["raw codes"] += raw
    stats["admitted"] += len(actual)
    stats["empty lists"] += not actual
    stats["reference bank gates"] += bank_cost
    stats["mask gates"] += 5*h*d
    stats["advance gates"] += clock.count-5*h*d
    stats["admission gates"] += raw*price
    return actual, charge


def gap_index(x, others):
    levels = set(others)
    return 2*sum(y < x for y in levels)+int(x in levels)


def legacy_order(codes, left, right, stats):
    """Only for the old Python script comparison, after checking lex order."""
    if right is None:
        q = sum(r >= 0 for r, _ in left[0])
        ordered = sorted(codes, key=lambda c: gap_index(c[q], c[:q]+c[q+1:]))
        assert ordered == list(gap_codes(left))
        kind = "insert"
    else:
        ordered = sorted(codes, key=lambda c: tuple(gap_index(x, c[:i]) for i, x in enumerate(c)))
        assert ordered == list(mirror.join_codes(left, right))
        kind = "join"
    stats[kind+" order changes"] += codes != ordered
    return ordered


def check_odometer():
    """Exhaust small activity masks at minimal and widened word sizes."""
    cases = rows = gates = 0
    for h in range(5):
        for layout in product((False, True), repeat=h):
            p = sum(layout)
            for d in (p.bit_length(), h.bit_length()+2):
                g = score.Signed()
                ref = product(*(range(p+1) if on else (0,) for on in layout))
                for row, expected in zip(odometer(g, layout, d), ref, strict=True):
                    assert tuple(map(value, row)) == expected
                    rows += 1
                assert g.count == 5*h*d+(p+1)**p*h*(10*d+6)
                cases += 1
                gates += g.count
    # At the maximum word, overflow must be masked by reset. Check the
    # final carry across blank slots without traversing the entire product.
    for d in range(1, 10):
        high, zero = [1]*d, [0]*d
        layout = [False, True]*(2**d-1)+[False]
        g = score.Signed()
        bound = pin_count(g, layout, d)
        assert bound == high
        last = tuple(high if on else zero for on in layout)
        done, row = advance(g, layout, bound, last)
        assert done and row == (zero,)*len(layout)
        assert g.count == len(layout)*(5*d+10*d+6)
    print("Odometer", cases, "mask/width pairs,", rows, "rows,", gates, "gates")


def check_frames():
    """Test empty lists, zero-width records and repeated padded records."""
    cases = 0
    for n in range(6):
        for suffix in product((0, 1), repeat=n):
            for layout, d in (((), 1), ((False,), 0), ((False, True, False), 2)):
                row = tuple(wires(d, int(on)) for on in layout)
                expected = tuple(word+[0] for word, on in zip(row, layout) if on)
                for count in range(3):
                    stats = Counter()
                    got = list(transport(layout, d, [row]*count, stats, "compact", bytes(suffix)))
                    assert got == [expected]*count
                    assert stats["reads"] == stats["writes"] == count*(len(layout)*d+1)+1
                    cases += 1
    print("Framed stream checks", cases)


def main():
    check_odometer()
    check_frames()
    stats = Counter()
    # Exhaust all two-slot masks, relative ranks and coverage patterns.
    fields = [(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1)]
    rows = [(bag, ()) for bag in product(fields, repeat=2)
            if not any(r == 1 for r, _ in bag) or any(r == 0 for r, _ in bag)]
    for left in rows:
        sweep(left, None, stats)
        for right in rows:
            sweep(left, right, stats)
    tied = (((0, 0), (-1, 0), (1, 0)), ((0, 2, 0, 1),))
    for right in (None, tied, (tied[0], ((0, 2, 1, 1),))):
        codes, _ = sweep(tied, right, stats)
        legacy_order(codes, tied, right, stats)
    # Two disjoint ordered pairs below a shared label have 13 weak merges.
    # The relative rank of the right occurrences changes the array order.
    chains = (((2, 0), (-1, 0)), ((0, -1, 0, 1), (0, -2, 1, 1)))
    merged, _ = sweep(chains, chains, stats)
    assert len(merged) == 13 and legacy_order(merged, chains, chains, stats) != merged
    assert sweep(((), ()), ((), ()), stats)[0] == [()]
    assert stats["reads"] == stats["writes"]
    # The largest digit may fill the low d bits. The unused tick must fit.
    for d in range(1, 10):
        bank(2**d-1, d)
    assert all(stats[k] for k in ("empty pin sets", "empty lists", "incompatible",
                                  "nonfixed", "admitted", "compact padded positions"))
    print("Code sweeps", stats)


if __name__ == "__main__":
    main()
