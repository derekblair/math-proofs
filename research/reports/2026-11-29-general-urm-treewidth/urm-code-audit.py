"""Generate rank codes from words and compare with gaps and merged chains.

Fetch the child fields once, then check the masked odometer against the
Cartesian product. Screen each generated record immediately and pop
passing records in reverse order. The gap and chain references visit
only valid extensions.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from typing import NamedTuple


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


def transfer(stats, kind, direction, size):
    stats[kind+" "+direction] += size
    stats[direction] += size


def fetch_phase(bound, done, layout, row, stats, suffix=b""):
    """Write and read the top digit, carry flag and each enable/word pair."""
    d = len(bound)
    tape = bytearray([*bound, done])
    for on, word in zip(layout, row, strict=True):
        tape.append(on)
        tape.extend(word)
    assert len(tape) == (len(layout)+1)*(d+1)
    transfer(stats, "bank", "writes", len(tape))
    stats["peak bank bits"] = max(stats["peak bank bits"], len(tape))
    source = iter(tape+suffix)

    def take():
        return [next(source) for _ in range(d)]

    top, flag = take(), next(source)
    mask, words = [], []
    for _ in layout:
        mask.append(next(source))
        words.append(take())
    assert bytes(source) == suffix
    transfer(stats, "bank", "reads", len(tape))
    assert (top, flag, mask, tuple(words)) == (bound, done, list(layout), row)
    return top, flag, mask, tuple(words)


def odometer(g, layout, d, stats):
    h = len(layout)
    bound = pin_count(g, layout, d)
    assert value(bound) == sum(layout) and g.count == 5*h*d
    row = start = tuple([0]*d for _ in layout)
    done = False
    while True:
        bound, done, layout, row = fetch_phase(bound, done, layout, row, stats)
        if observe(stats, "phase flags", done):
            break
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


class Child(NamedTuple):
    active: list
    covered: list
    ranks: list


def row_width(b, m, d):
    return 2*b+m+(b+3*m)*d


def row_limit(b, d):
    return 5*b+10*b*d


def write_child(b, d, row):
    """Untagged rowField. The Python score's low bit is the complement of selection."""
    bag, edges = row
    private = {v for e in edges for v in e[:2] if v < 0}
    n, m = len(private), len(edges)
    assert private == set(range(-n, 0)) and len(bag) == b
    assert max(n, m) <= 3*b and d == max(7*b+1, b+n+m+1).bit_length()
    bits = bytearray(r >= 0 for r, _ in bag)
    bits.extend(c for _, c in bag)
    for e in edges:
        for v in e[:2]:
            assert -n <= v < b
            bits.extend(wires(d, v if v >= 0 else b-1-v))
    bits.extend(1-f for *_, f in edges)
    for rank in [max(0, r) for r, _ in bag]+[r for _, _, r, _ in edges]:
        assert 0 <= rank <= b+m
        bits.extend(wires(d, rank))
    assert len(bits) == row_width(b, m, d) <= row_limit(b, d)
    return bits


def parse_child(b, m, d, payload):
    """Use the actual fetched words for comparisons. Decode the entire row for the oracle."""
    source = iter(payload)

    def take(k):
        return [next(source) for _ in range(k)]

    def vertex():
        x = value(take(d))
        return x if x < b else b-1-x

    active, covered = take(b), take(b)
    ends = [(vertex(), vertex()) for _ in range(m)]
    selected = take(m)
    ranks = [take(d) for _ in range(b+m)]
    assert next(source, None) is None
    bag = tuple((value(ranks[i]) if active[i] else -1, covered[i]) for i in range(b))
    edges = tuple((*ends[i], value(ranks[b+i]), 1-selected[i]) for i in range(m))
    return Child(active, covered, ranks), (bag, edges)


def fetch_children(b, d, rows, stats, suffix=SUFFIX):
    """One fixed-size pull for the group, with the left child first."""
    lengths = [len(edges) for _, edges in rows]
    widths = [row_width(b, m, d) for m in lengths]
    tape = b"".join(write_child(b, d, row) for row in rows)
    data = memoryview(tape+suffix)
    size = sum(widths)
    payload = data[:size]
    assert len(tape) == len(payload) == size and data[size:] == suffix
    stats["child writes"] += len(tape)
    stats["child reads"] += len(payload)
    stats["writes"] += len(tape)
    stats["reads"] += len(payload)
    stats["child fetches"] += 1
    stats["child rows"] += len(rows)
    result, start = [], 0
    for m, width, expected in zip(lengths, widths, rows, strict=True):
        child, recovered = parse_child(b, m, d, payload[start:start+width])
        assert all(on or not any(word) for on, word in zip(child.active, child.ranks[:b], strict=True))
        assert recovered == expected
        result.append(child)
        start += width
    assert start == size
    return result, size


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


def fetch_record(layout, d, tape, stats, kind):
    """The top of either bit stack is the last byte, one byte per bit."""
    if not observe(stats, kind+" markers", tape.pop()):
        transfer(stats, kind, "reads", 1)
        return None
    record = bytearray([1])
    words = []
    for on in layout:
        word = [tape.pop() for _ in range(d)]
        record.extend(word)
        words.append(word)
        stats[kind+" padded positions"] += not on
    transfer(stats, kind, "reads", len(record))
    return record, tuple(words)


def push_passing(layout, d, rows, accept, stats, suffix=SUFFIX):
    """Keep one scratch record and a reversed stack above an untouched suffix."""
    width = len(layout)*d+1
    stack = bytearray(reversed(suffix))
    stack.append(0)
    transfer(stats, "compact", "writes", 1)
    count = 0
    peak = 0
    for row in rows:
        count += 1
        scratch = bytearray(bit for word in reversed(row) for bit in reversed(word))
        scratch.append(1)
        assert len(scratch) == width
        transfer(stats, "raw", "writes", len(scratch))
        live = len(stack)-len(suffix)+len(scratch)
        assert live <= 1+count*width
        peak = max(peak, live)
        stats["peak raw bits"] = max(stats["peak raw bits"], len(scratch))
        record, words = fetch_record(layout, d, scratch, stats, "raw")
        assert not scratch and words == row
        if observe(stats, "admission bits", accept(words)):
            stack.extend(reversed(record))
            transfer(stats, "compact", "writes", len(record))
        assert len(stack)-len(suffix) <= live
    scratch = bytearray([0])
    transfer(stats, "raw", "writes", len(scratch))
    live = len(stack)-len(suffix)+len(scratch)
    peak = max(peak, live)
    # At most all proposals plus two stops, or all passing records
    # plus their stop and one scratch record, whichever is smaller.
    assert peak <= min(2+count*width, len(stack)-len(suffix)+width)
    stats["peak code bits"] = max(stats["peak code bits"], peak)
    stats["peak raw bits"] = max(stats["peak raw bits"], len(scratch))
    stop = fetch_record(layout, d, scratch, stats, "raw")
    assert stop is None and not scratch
    return stack


def pop_passing(layout, d, stack, stats, suffix=SUFFIX):
    """Consume a complete record before each trial, until the initial stop."""
    while True:
        prior = len(stack)
        item = fetch_record(layout, d, stack, stats, "compact")
        if item is None:
            assert len(stack)+1 == prior and stack[::-1] == suffix
            return
        record, words = item
        assert len(stack)+len(record) == prior and len(stack) > len(suffix)
        yield words


def guarded(g, enabled, result):
    return g.either(g.xor(enabled, 1), result)


def density(g, d, enabled, words):
    counts, price = reindex.circuit(d, words, enabled)
    ok = 1
    for on, count, word in zip(enabled, counts, words, strict=True):
        equal = equal_word(g, wires(d+1, count), word+[0])
        ok = g.both(ok, guarded(g, on, equal))
    return ok, price


def restriction(g, enabled, old, new):
    """Guard both axes by the left activity. Mask the old comparison by its own row."""
    assert len(enabled) == len(old.ranks) == len(new)
    live = old.active+[True]*(len(new)-len(old.active))
    passed = 1
    for i, x in enumerate(old.ranks):
        row = 1
        for j, y in enumerate(old.ranks):
            before = g.wins(y, x)
            masked = g.both(live[i], g.both(live[j], before))
            after = g.wins([0]+new[j], [0]+new[i])
            same = g.xor(g.xor(masked, after), 1)
            row = g.both(row, guarded(g, enabled[j], same))
        passed = g.both(passed, guarded(g, enabled[i], row))
    return passed


def compatible(g, left, right):
    ok = 1
    for x, a, y, b in zip(left.active, left.covered, right.active, right.covered, strict=True):
        mismatch = g.xor(x, y)
        ok = g.both(ok, g.xor(g.either(mismatch, g.both(a, b)), 1))
    return ok


def test_words(d, layout, children, words, stats):
    """Use only the parsed child buses and the padded proposal."""
    g = score.Signed()
    fixed, counters = density(g, d, layout, words)
    left = children[0]
    b = len(left.active)
    split = len(left.ranks)
    if len(children) == 1:
        l = restriction(g, layout[:split], left, words[:b]+words[b+1:])
        passed = g.both(fixed, l)
    else:
        right = children[1]
        fit = compatible(g, left, right)
        l = restriction(g, layout[:split], left, words[:split])
        r = restriction(g, layout[:b]+layout[split:], right, words[:b]+words[split:])
        passed = g.both(fit, g.both(fixed, g.both(l, r)))
        stats["incompatible"] += not fit
    return passed, fixed, g.count+counters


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


def stream_codes(left, right, stats, compare_orders=False):
    """Return an iterator in pop order for the right fold, plus its gate bill."""
    bag, edges = left
    b, m = len(bag), len(edges)
    d = (7*b+1).bit_length()
    reads, writes = stats["reads"], stats["writes"]
    rows = (left,) if right is None else (left, right)
    children, child_bits = fetch_children(b, d, rows, stats)
    lhs = children[0]
    live = lhs.active
    extra = 1 if right is None else len(right[1])
    layout = live+[True]*(m+extra)
    h, p = len(layout), sum(layout)
    assert p < 2**d

    left_mask = live+[True]*m
    price = fixed_price(h, d)+side_price(b+m, d)
    ignored_pairs = (b+m)**2-sum(left_mask)**2
    if right is None:
        price += 1
        reference = list(gap_codes(left))
        kind = "insert"
    else:
        right_mask = live+[True]*extra
        price += 5*b+side_price(b+extra, d)+3
        ignored_pairs += (b+extra)**2-sum(right_mask)**2
        reference = list(mirror.all_codes(left, right))
        kind = "join"
    alphabet, bank_cost = bank(p, d)
    clock = score.Signed()
    charge = 0
    raw = 0
    previous = None
    controls = stats["controls"]
    bank_reads = stats["bank reads"]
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
        passed, fixed, cost = test_words(d, layout, children, words, stats)
        assert fixed == all(x == sum(y < x for y in code) for x in code)
        assert cost == price
        charge += cost
        stats["nonfixed"] += not fixed
        return passed

    stack = push_passing(layout, d, proposals(layout, alphabet, d, clock, stats), accept, stats)
    assert next(originals, None) is None
    assert raw == (p+1)**p
    bank_bits = (raw+1)*(h+1)*(d+1)
    assert stats["bank reads"]-bank_reads == bank_bits <= 2*raw*(7*b+2)*(d+1)
    expected = sorted(reference)
    assert len(expected) <= raw and len(set(expected)) == len(expected)
    assert len(stack)-len(SUFFIX) == 1+len(expected)*(h*d+1)

    def deliver():
        source = pop_passing(layout, d, stack, stats)
        for words, target in zip(source, reversed(expected), strict=True):
            # Check all copied bits, including the padding ignored by the trial.
            assert words == pad(layout, d, (wires(d, x) for x in target))
            pins = tuple(w for w, on in zip(words, layout, strict=True) if on)
            code = tuple(map(value, pins))
            assert code == target and all(0 <= v <= p for v in code)
            assert tuple(wires(d, v) for v in code) == pins
            yield code
        assert stats["controls"]-controls == 3*raw+len(expected)+3 <= 7*raw
        bits = (raw+len(expected))*(h*d+1)+2
        assert stats["reads"]-reads == stats["writes"]-writes == bits+child_bits+bank_bits
        assert bits <= 2*raw*((7*b+1)*d+2)
        assert child_bits <= len(rows)*row_limit(b, d)
        assert 2*(bits+child_bits) <= raw*(4*((7*b+1)*d+2)+4*row_limit(b, d))
        if compare_orders:
            legacy_order(expected, left, right, stats)

    assert clock.count == 5*h*d+raw*h*(10*d+6)
    charge += clock.count
    assert charge == 5*h*d+raw*(h*(10*d+6)+price) <= raw*limit(b, d)
    stats[kind+" sweeps"] += 1
    stats[kind+" child bits"] += child_bits
    stats["empty pin sets"] += not p
    stats["raw codes"] += raw
    stats["admitted"] += len(expected)
    stats["empty lists"] += not expected
    stats["reference bank gates"] += bank_cost
    stats["mask gates"] += 5*h*d
    stats["advance gates"] += clock.count-5*h*d
    stats["admission gates"] += raw*price
    stats["disabled targets"] += raw*(h-p)
    stats["disabled pairs"] += raw*ignored_pairs
    return deliver(), charge


def sweep(left, right, stats):
    codes, charge = stream_codes(left, right, stats)
    return list(codes)[::-1], charge


def check_controls(stats):
    n, m = stats["raw codes"], stats["admitted"]
    groups = stats["insert sweeps"] + stats["join sweeps"]
    assert stats["phase flags"] == stats["raw markers"] == n+groups
    assert stats["admission bits"] == n
    assert stats["compact markers"] == m+groups
    assert stats["controls"] == 3*n+m+3*groups <= 7*n
    assert stats["disabled targets"] == stats["raw padded positions"]
    assert stats["child fetches"] == groups
    assert stats["child rows"] == groups+stats["join sweeps"]
    assert stats["child reads"] == stats["child writes"] == (
        stats["insert child bits"]+stats["join child bits"])
    assert stats["bank reads"] == stats["bank writes"]
    for metric in ("reads", "writes"):
        assert stats[metric] == sum(stats[k+" "+metric] for k in ("raw", "compact", "child", "bank"))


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
                assert stats["reads"] == stats["writes"] == ((p+1)**p+1)*(h+1)*(d+1)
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


def check_banks():
    """Every small bank, even unreachable phases, over every short suffix."""
    cases = 0
    stats = Counter()
    for h, d in ((0, 0), (0, 2), (2, 0), (2, 1), (1, 3)):
        width = (h+1)*(d+1)
        for bits in product((0, 1), repeat=width):
            top, flag = list(bits[:d]), bits[d]
            mask = bits[d+1::d+1]
            words = tuple(list(bits[i+1:i+d+1]) for i in range(d+1, width, d+1))
            assert len(mask) == len(words) == h
            for k in range(6):
                for suffix in product((0, 1), repeat=k):
                    fetch_phase(top, flag, mask, words, stats, bytes(suffix))
                    cases += 1
    assert stats["reads"] == stats["writes"]
    print("Bank round trips", cases, "cases with suffixes", stats)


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
                        # Include the same suffix behind the stop on the stack.
                        replay = Counter()
                        decisions = iter(keep)
                        stack = push_passing(layout, d, [row]*count, lambda _: next(decisions),
                                             replay, bytes(suffix))
                        assert next(decisions, None) is None
                        assert stack[::-1] == compact+bytes(suffix)
                        popped = list(pop_passing(layout, d, stack, replay, bytes(suffix)))
                        assert popped == [row]*sum(keep)
                        assert replay.pop("peak code bits") <= len(tape)+1
                        assert replay.pop("peak raw bits") == (width if count else 1)
                        assert replay == stats
                        filters += 1
    print("Framed stream checks", cases, "filter patterns with suffixes", filters)


def check_children():
    """Compare with the existing tagged key writer and vary the trailing bits."""
    keys = load("key-bits")
    empty = ((), ())
    off = (((-1, 0),), ())
    full = (((4, 1),), ((0, -1, 1, 0), (-2, -3, 2, 1), (-3, -2, 2, 0)))
    fixtures = ((empty,), (empty, empty), (off,), (full,), (off, full), (full, off))
    stats = Counter()
    for rows in fixtures:
        b = len(rows[0][0])
        d = (7*b+1).bit_length()
        for bag, edges in rows:
            # The older Python tags store low score bits in the selection field.
            as_selected = tuple((x, y, r, 1-f) for x, y, r, f in edges)
            tagged = keys.tag((bag, as_selected))
            n = len(keys.radix.slots.ghosts(edges))
            body = write_child(b, d, (bag, edges))
            assert body == tagged[n+len(edges)+2:]
            if (bag, edges) == full:
                assert len(body) == row_limit(b, d)
        for k in range(6):
            for suffix in product((0, 1), repeat=k):
                fetch_children(b, d, rows, stats, bytes(suffix))
    assert stats["child fetches"] == len(fixtures)*63
    assert stats["child reads"] == stats["child writes"]
    print("Child payloads with suffixes", stats)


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
                        pins = Child([x >= 0 for x in old], [0]*h,
                                     [wires(d, max(0, x)) for x in old])
                        actual = restriction(g, enabled, pins, words)
                        expected = all((row[i] <= row[j]) == (0 <= old[i] <= old[j])
                                       for i in live for j in live)
                        assert actual == expected and g.count == side_price(h, d)
                        stats["child tests"] += 1
                        stats["conflicting masks"] += any((x >= 0) != on
                                                          for x, on in zip(old, enabled))
    assert all(stats.values())
    print("Padded admission", stats)


def check_raw_children():
    """Exhaust one-slot payloads and pairs, including invalid rank fields."""
    totals = Counter()
    b, d = 1, 4
    width = row_width(b, 0, d)
    for arity in (1, 2):
        for bits in product((0, 1), repeat=arity*width):
            children = [parse_child(b, 0, d, bits[i:i+width])[0]
                        for i in range(0, len(bits), width)]
            layout = children[0].active+[True]*(arity == 1)
            h, p = len(layout), sum(layout)
            count = (p+1)**p
            stats = Counter()
            g = score.Signed()
            tape = write_raw(layout, d, odometer(g, layout, d, stats))

            def accept(words):
                keep, _, cost = test_words(d, layout, children, words, stats)
                stats["tests"] += cost
                return keep

            compact = filter_tape(layout, d, tape, accept, stats)
            price = fixed_price(h, d)+arity*side_price(b, d)+(1 if arity == 1 else 5*b+3)
            assert g.count+stats["tests"] == 5*h*d+count*(h*(10*d+6)+price)
            assert stats["controls"] == 3*count+2
            # With no occurrences each child contributes at most one pin.
            # Its only comparison is reflexive even for an invalid rank.
            if arity == 1:
                kept = 3 if bits[0] else 1
            else:
                kept = int(bits[0] == bits[width] and not (bits[1] and bits[width+1]))
            assert len(compact) == kept*(h*d+1)+1 <= len(tape) == count*(h*d+1)+1
            bank_bits = (count+1)*(h+1)*(d+1)
            assert stats["bank reads"] == stats["bank writes"] == bank_bits
            transfers = stats["reads"]+stats["writes"]+len(compact)
            assert transfers == (2*count+kept)*(h*d+1)+3+2*bank_bits

            # Replay the same arbitrary child input with one proposal at a time.
            replay = Counter()
            clock = score.Signed()
            rows = odometer(clock, layout, d, replay)

            def test(words):
                keep, _, cost = test_words(d, layout, children, words, replay)
                replay["tests"] += cost
                return keep

            stack = push_passing(layout, d, rows, test, replay)
            assert replay["tests"] == stats["tests"]
            assert replay["reads"]+replay["writes"] == transfers
            assert replay["controls"] == stats["controls"] and clock.count == g.count
            assert replay["compact writes"] == len(compact)
            assert replay["peak code bits"] <= len(tape)+1
            width_code = h*d+1
            chunks = [compact[i:i+width_code] for i in range(0, len(compact)-1, width_code)]
            assert stack[::-1] == b"".join(reversed(chunks))+b"\0"+SUFFIX
            totals["inputs"] += 1
            totals["invalid ranks"] += any(value(c.ranks[0]) > b for c in children)
            totals["proposals"] += count
            totals["output bits"] += len(compact)
            totals["bank bits each way"] += bank_bits
    assert totals["inputs"] == 2**width+2**(2*width)
    print("Arbitrary child bits", totals)


def main():
    check_odometer()
    check_banks()
    check_frames()
    check_children()
    check_wires()
    check_masks()
    check_raw_children()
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
