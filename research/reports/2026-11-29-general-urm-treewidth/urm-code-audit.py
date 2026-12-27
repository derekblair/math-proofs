"""Generate rank codes from words and compare with gaps and merged chains.

Check the masked odometer against the Cartesian product. Run admission
on every padded position, then copy whole passing records. The gap and
chain references visit only valid extensions.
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


def observe(stats, kind, bit):
    """One control observation, independent of gates and tape transfers."""
    stats[kind] += 1
    stats["controls"] += 1
    return bit


def odometer(g, layout, d, stats):
    h = len(layout)
    bound = pin_count(g, layout, d)
    assert value(bound) == sum(layout) and g.count == 5*h*d
    row = start = tuple([0]*d for _ in layout)
    done = False
    while not observe(stats, "phase flags", done):
        yield row
        before = g.count
        done, row = advance(g, layout, bound, row)
        assert g.count-before == h*(10*d+6)
    assert row == start


def pad(layout, d, words):
    source = iter(words)
    row = tuple(next(source)[:d] if on else [0]*d for on in layout)
    assert next(source, None) is None
    return row


def proposals(layout, alphabet, d, g, stats):
    reference = products(layout, alphabet)
    for row in odometer(g, layout, d, stats):
        assert row == pad(layout, d, next(reference))
        yield row
    assert next(reference, None) is None


def write_raw(layout, d, rows):
    """Emit each strip before advancing the counter."""
    tape = bytearray()
    count = 0
    for row in rows:
        tape.append(1)
        for on, digit in zip(layout, row, strict=True):
            assert len(digit) == d and (on or not any(digit))
            tape.extend(digit)
        count += 1
    tape.append(0)
    assert len(tape) == count*(len(layout)*d+1)+1
    return tape


SUFFIX = bytes([1, 1, 0, 1, 0, 1])


def records(layout, d, tape, stats, kind, suffix=SUFFIX):
    """Fetch until the first false marker. Retain the original record bits."""
    data = memoryview(tape + suffix)
    pos = 0
    while observe(stats, kind+" markers", data[pos]):
        start = pos
        pos += 1
        recovered = []
        for on in layout:
            word = data[pos:pos+d]
            assert len(word) == d
            pos += d
            recovered.append(list(word))
            if not on:
                stats[kind+" padded positions"] += 1
        yield data[start:pos], tuple(recovered)
    pos += 1
    assert pos == len(tape) and data[pos:] == suffix
    stats[kind+" writes"] += len(tape)
    stats[kind+" reads"] += pos
    stats["writes"] += len(tape)
    stats["reads"] += pos


def filter_tape(layout, d, tape, accept, stats, suffix=SUFFIX):
    """One admission test per raw record, with no repacking on success."""
    out = bytearray()
    for record, words in records(layout, d, tape, stats, "raw", suffix):
        if observe(stats, "admission bits", accept(words)):
            out.extend(record)
    out.append(0)
    return out


def read_compact(layout, d, tape, stats, suffix=SUFFIX):
    return [tuple(w for w, on in zip(words, layout, strict=True) if on)
            for _, words in records(layout, d, tape, stats, "compact", suffix)]


def guarded(g, enabled, result):
    return g.either(g.xor(enabled, 1), result)


def density(g, d, enabled, words):
    counts, price = reindex.circuit(d, words, enabled)
    ok = 1
    for on, count, word in zip(enabled, counts, words, strict=True):
        equal = equal_word(g, wires(d+1, count), word+[0])
        ok = g.both(ok, guarded(g, on, equal))
    return ok, price


def restriction(g, d, enabled, old, new):
    """Guard both axes by the left activity. Mask the old comparison by its own row."""
    assert len(enabled) == len(old) == len(new)
    passed = 1
    for i, x in enumerate(old):
        row = 1
        for j, y in enumerate(old):
            before = g.wins(wires(d, max(y, 0)), wires(d, max(x, 0)))
            masked = g.both(int(x >= 0), g.both(int(y >= 0), before))
            after = g.wins([0]+new[j], [0]+new[i])
            same = g.xor(g.xor(masked, after), 1)
            row = g.both(row, guarded(g, enabled[j], same))
        passed = g.both(passed, guarded(g, enabled[i], row))
    return passed


def compatible(g, left, right):
    ok = 1
    for (x, a), (y, b) in zip(left, right, strict=True):
        mismatch = g.xor(int(x >= 0), int(y >= 0))
        ok = g.both(ok, g.xor(g.either(mismatch, g.both(a, b)), 1))
    return ok


def fixed_price(h, d):
    return h*(h*(11*d+6)+2*d+6)


def side_price(l, d):
    return l*(l*(12*d+13)+3)


def limit(b, d):
    h = 7*b+1
    return 5*h*d+h*(10*d+6)+5*b+fixed_price(h, d)+2*side_price(h, d)+3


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
    extra = 1 if right is None else len(right[1])
    layout = live+[True]*(m+extra)
    h, p, d = len(layout), sum(layout), (7*b+1).bit_length()
    assert p < 2**d

    def old(row):
        xs = [r for r, _ in row[0]]
        xs.extend(r for _, _, r, _ in row[1])
        assert all(-1 <= x < 2**d for x in xs)
        return xs

    lhs, left_mask = old(left), live+[True]*m
    price = fixed_price(h, d)+side_price(len(lhs), d)
    ignored_pairs = len(lhs)**2-sum(left_mask)**2
    if right is None:
        price += 1
        reference = list(gap_codes(left))
        kind = "insert"
    else:
        rhs, right_mask = old(right), live+[True]*extra
        price += 5*b+side_price(len(rhs), d)+3
        ignored_pairs += len(rhs)**2-sum(right_mask)**2
        reference = list(mirror.all_codes(left, right))
        kind = "join"
    alphabet, bank_cost = bank(p, d)
    clock = score.Signed()
    charge = 0
    raw = 0
    previous = None
    reads, writes = stats["reads"], stats["writes"]
    controls = stats["controls"]
    tape = write_raw(layout, d, proposals(layout, alphabet, d, clock, stats))
    originals = products(layout, alphabet)

    def accept(words):
        nonlocal previous, raw, charge
        original = next(originals)
        assert words == pad(layout, d, original)
        raw += 1
        code = tuple(map(value, original))
        padded = tuple(map(value, words))
        assert previous is None or previous < padded
        previous = padded
        g = score.Signed()
        fixed, counters = density(g, d, layout, words)
        assert fixed == all(x == sum(y < x for y in code) for x in code)
        if right is None:
            l = restriction(g, d, left_mask, lhs, words[:b]+words[b+1:])
            passed = g.both(fixed, l)
        else:
            fit = compatible(g, bag, right[0])
            l = restriction(g, d, left_mask, lhs, words[:b+m])
            r = restriction(g, d, right_mask, rhs, words[:b]+words[b+m:])
            passed = g.both(fit, g.both(fixed, g.both(l, r)))
            stats["incompatible"] += not fit
        assert g.count+counters == price
        charge += g.count+counters
        stats["nonfixed"] += not fixed
        return passed

    compact = filter_tape(layout, d, tape, accept, stats)
    assert next(originals, None) is None
    assert raw == (p+1)**p
    # Check every copied bit, including the blanks skipped by the final reader.
    expected = sorted(reference)
    encoded = (pad(layout, d, (wires(d, x) for x in code)) for code in expected)
    assert compact == write_raw(layout, d, encoded)
    recovered = read_compact(layout, d, compact, stats)
    assert len(recovered) <= raw
    actual = [tuple(map(value, words)) for words in recovered]
    for code, words in zip(actual, recovered, strict=True):
        assert all(0 <= v <= p for v in code)
        assert tuple(wires(d, v) for v in code) == words
    assert actual == expected and len(set(actual)) == len(actual)
    assert stats["controls"]-controls == 3*raw+len(actual)+3 <= 7*raw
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
    stats["disabled targets"] += raw*(h-p)
    stats["disabled pairs"] += raw*ignored_pairs
    return actual, charge


def check_controls(stats):
    n, m = stats["raw codes"], stats["admitted"]
    groups = stats["insert sweeps"] + stats["join sweeps"]
    assert stats["phase flags"] == stats["raw markers"] == n+groups
    assert stats["admission bits"] == n
    assert stats["compact markers"] == m+groups
    assert stats["controls"] == 3*n+m+3*groups <= 7*n
    assert stats["disabled targets"] == stats["raw padded positions"]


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
                stats = Counter()
                ref = product(*(range(p+1) if on else (0,) for on in layout))
                for row, expected in zip(odometer(g, layout, d, stats), ref, strict=True):
                    assert tuple(map(value, row)) == expected
                    rows += 1
                assert stats["phase flags"] == (p+1)**p+1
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
    """Try all pass patterns on empty, zero-width and repeated records."""
    cases = filters = 0
    for n in range(6):
        for suffix in product((0, 1), repeat=n):
            for layout, d in (((), 1), ((False,), 0), ((False, True, False), 2)):
                row = tuple(wires(d, int(on)) for on in layout)
                expected = tuple(word for word, on in zip(row, layout) if on)
                for count in range(3):
                    tape = write_raw(layout, d, [row]*count)
                    width = len(layout)*d+1
                    assert len(tape) == count*width+1
                    cases += 1
                    for keep in product((0, 1), repeat=count):
                        stats = Counter()
                        decisions = iter(keep)
                        compact = filter_tape(layout, d, tape, lambda _: next(decisions),
                                              stats, bytes(suffix))
                        assert next(decisions, None) is None
                        assert compact == tape[:width]*sum(keep)+bytes([0])
                        got = read_compact(layout, d, compact, stats, bytes(suffix))
                        assert got == [expected]*sum(keep)
                        assert stats["raw reads"] == count*width+1
                        assert stats["compact reads"] == sum(keep)*width+1
                        assert stats["reads"] == stats["writes"] == (count+sum(keep))*width+2
                        assert stats["controls"] == 2*count+sum(keep)+2
                        filters += 1
    print("Framed stream checks", cases, "filter patterns with suffixes", filters)


def check_wires():
    """Use distinct payloads and include words outside the code alphabet."""
    cases = vectors = outside = passed = 0
    for h in range(5):
        for layout in product((False, True), repeat=h):
            p = sum(layout)
            for d in range(p.bit_length(), 4):
                # Pack by physical address. Only the reference and the final
                # reader project onto the live positions.
                live = [i for i, on in enumerate(layout) if on]
                rows = list(product(*(range(2**d) if on else (0,) for on in layout)))
                tape = write_raw(layout, d, (tuple(wires(d, x) for x in r) for r in rows))
                stats = Counter()
                ref = iter(rows)

                def check(words):
                    row = next(ref)
                    assert words == tuple(wires(d, x) for x in row)
                    g = score.Signed()
                    keep, price = density(g, d, layout, words)
                    assert g.count+price == fixed_price(h, d)
                    return keep

                compact = filter_tape(layout, d, tape, check, stats)
                assert next(ref, None) is None
                expected = [r for r in rows
                            if all(r[i] == sum(r[j] < r[i] for j in live) for i in live)]
                width = h*d+1
                chunks = [tape[k:k+width] for k in range(0, len(tape)-1, width)]
                selected = set(expected)
                assert compact == b"".join(chunk for row, chunk in zip(rows, chunks, strict=True)
                                          if row in selected)+bytes([0])
                codes = read_compact(layout, d, compact, stats)
                assert codes == [tuple(wires(d, r[i]) for i in live) for r in expected]
                assert all(value(word) <= p for code in codes for word in code)
                assert stats["controls"] == 2*len(rows)+len(expected)+2
                outside += sum(any(x > p for x in r) for r in rows)
                cases += 1
                vectors += len(rows)
                passed += len(codes)
    assert outside > 0
    print("Pin wiring", cases, "mask/width pairs,", vectors, "vectors,",
          outside, "outside alphabet,", passed, "fixed points")


def check_masks():
    """Vary every padded digit and every child field independently.

    The oracle discards disabled positions before comparing integers.
    Test the child result even when density or compatibility would fail.
    """
    stats = Counter()
    for h in range(4):
        for enabled in product((False, True), repeat=h):
            live = [i for i, on in enumerate(enabled) if on]
            p = len(live)
            for d in range(p.bit_length(), 3):
                for row in product(range(2**d), repeat=h):
                    words = tuple(wires(d, x) for x in row)
                    g = score.Signed()
                    fixed, counters = density(g, d, enabled, words)
                    assert fixed == all(row[i] == sum(row[j] < row[i] for j in live)
                                        for i in live)
                    assert counters+g.count == fixed_price(h, d)
                    stats["vectors"] += 1
                    stats["zero width"] += d == 0
                    stats["nonzero padding"] += any(x and not on for x, on in zip(row, enabled))
                    stats["outside alphabet"] += any(row[i] > p for i in live)
                    stats["tied pins"] += len({row[i] for i in live}) < p
                    for old in product(range(-1, 2**d), repeat=h):
                        g = score.Signed()
                        actual = restriction(g, d, enabled, old, words)
                        expected = all((row[i] <= row[j]) == (0 <= old[i] <= old[j])
                                       for i in live for j in live)
                        assert actual == expected and g.count == side_price(h, d)
                        stats["child tests"] += 1
                        stats["conflicting masks"] += any((x >= 0) != on
                                                          for x, on in zip(old, enabled))
    assert all(stats.values())
    print("Padded admission", stats)


def main():
    check_odometer()
    check_frames()
    check_wires()
    check_masks()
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
    check_controls(stats)
    # The largest digit may fill the low d bits. The unused tick must fit.
    for d in range(1, 10):
        bank(2**d-1, d)
    assert all(stats[k] for k in ("empty pin sets", "empty lists", "incompatible",
                                  "nonfixed", "admitted", "compact padded positions"))
    print("Code sweeps", stats)


if __name__ == "__main__":
    main()
