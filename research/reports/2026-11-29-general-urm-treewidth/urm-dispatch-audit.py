"""Compare bit-directed row dispatch with a buffered reader.

The standalone cases include malformed tags and inconsistent lane counts.
On producer inputs replace the payload fetch in the raw drain, both table
passes and the script reader. Supply generated width words and serial
additions. Share the producer, scans, insertion and linker routines.
"""
from collections import Counter
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


def audit(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


producer = audit("producer")
counter = audit("counter-tape")
widths = audit("width-bank")
frames = producer.frames


@cache
def bank(b):
    """Build both levels before seeing the dimension bits."""
    d = (7*b+1).bit_length()
    counts = Counter()

    def build(i, u, v):
        counts["nodes"] += 1
        if i == 2*d:
            counts["leaves"] += 1
            w = max(7*b+1, b+u+v+1).bit_length()
            return u, v, 2*b+v+(b+3*v)*w
        low = build(i+1, u, v)
        high = build(i+1, u+(1 << i), v) if i < d else build(i+1, u, v+(1 << (i-d)))
        return low, high

    root = build(0, 0, 0)
    assert counts["leaves"] == (1 << d)**2 <= (2*(7*b+1))**2
    assert counts["nodes"] == 2*counts["leaves"]-1
    return root


def dispatch(b, tape, pos, stats, words=None):
    d, h = (7*b+1).bit_length(), frames.keys.key_limit(b).bit_length()
    def word(n, x):
        return tuple(producer.gate.wires(n, x))

    unit, ones = word(d, 1), (1,)*h
    width, stride = words if words is not None else (word(h, b*(2+d)), word(h, 1+3*d))
    saved = bytearray()
    gates = tests = 0

    def tag(second):
        nonlocal pos, width, gates
        count = (0,)*d
        while pos < len(tape):
            pos += 1
            if not tape[pos-1]:
                break
            saved.append(1)
            count, _, cost = frames.ripple(count, unit)
            gates += cost
            if second:
                width, _, cost = frames.ripple(width, stride)
                gates += cost
        # The relay continuation supplies a stop even on an absent delimiter.
        saved.append(0)
        return count

    node = bank(b)
    for bit in tag(False)+tag(True):
        node = node[bit]
        stats["tests"] += 1
    u, v, k = node
    lanes = bytearray(k)
    while True:
        width, carry, cost = frames.ripple(width, ones)
        gates += cost
        tests += 1
        if not carry or pos == len(tape):
            break
        if tests <= k:
            lanes[tests-1] = tape[pos]
        saved.append(tape[pos])
        pos += 1
    return (u, v, bytes(lanes), pos), bytes(saved), gates, tests


def cases():
    stats = Counter()
    for b in range(5):
        d, h = (7*b+1).bit_length(), frames.keys.key_limit(b).bit_length()

        def check(tape):
            # Decode unbounded counts first, then reduce the registers
            # independently. In particular the width can wrap before v.
            a, stop, tail = tape.partition(b"\0")
            c, end, body = tail.partition(b"\0")
            u, v = len(a) % (1 << d), len(c) % (1 << d)
            width = (b*(2+d)+len(c)*(1+3*d)) % (1 << h)
            prefix = body[:width]
            w = max(7*b+1, b+u+v+1).bit_length()
            k = frames.admission.row_width(b, v, w)
            (x, y, bits, pos), saved, gates, tests = dispatch(b, tape, 0, stats)
            assert (x, y, bits) == (u, v, prefix[:k].ljust(k, b"\0"))
            assert tape[pos:] == body[width:] and saved == a+b"\0"+c+b"\0"+prefix
            assert tests == len(prefix)+1
            assert gates == 5*d*(len(a)+len(c))+5*h*(len(c)+tests)
            stats.update(cases=1, short=not stop or not end or width > len(body),
                         wraps=u != len(a) or v != len(c), overrun=len(prefix) > k,
                         padded=len(prefix) < k, suffix=pos < len(tape))

        for length in range(10):
            for bits in product(range(2), repeat=length):
                check(bytes(bits))
        body = b"\1\0"*(1 << h)
        for u, v in product(range(1 << d), repeat=2):
            check(frames.tagged(u, v, body))
            check(frames.tagged(u+(1 << d), v+(1 << d), body))
            if max(u, v) <= 3*b:
                k = frames.admission.row_width(b, v, d)
                row = frames.tagged(u, v, body[:k])
                check(row+row+b"\1")
                stats["duplicates"] += 1
    assert all(stats[k] for k in ("overrun", "padded", "short", "wraps", "suffix"))
    print("Dispatch frames", stats)


def replay():
    original, run = frames.raw_row, producer.check
    probe, ripple = frames.probe_record, frames.ripple
    stats = Counter()
    charges = Counter()

    # Memoize the bit traces, charging each invocation separately.
    @cache
    def transition(x, y):
        result = counter.execute(x, y, 0, ((), (), (), ()))
        assert result[:3] == ripple(x, y)
        return result

    def serial(x, y):
        low, carry, gates, extra = transition(x, y)
        charges["adds"] += 1
        charges["gates"] += gates
        charges["serial"] += extra
        return low, carry, gates

    @cache
    def generate(b):
        cost = Counter()
        x, y = widths.bank(b, frames.keys.key_limit(b).bit_length(), cost)
        return (tuple(x), tuple(y)), cost["work"], cost["limit"]

    def supply(b):
        words, work, limit = generate(b)
        charges.update(calls=1, generation=work, allowance=limit)
        return words

    def inspect(b, tape, pos, held, query, counts):
        if not tape[pos]:
            return probe(b, tape, pos, held, query, counts)
        d = (7*b+1).bit_length()
        supplied = dict(zip((b*(2+d), 1+3*d), supply(b), strict=True))

        def wires(w, n):
            word = supplied.pop(n)
            assert len(word) == w
            return word

        with patch.object(frames.admission, "wires", wires):
            got = probe(b, tape, pos, held, query, counts)
        assert not supplied
        return got

    def via(site):
        def fetch(b, data, pos, counts):
            got, saved, gates, tests = dispatch(b, data, pos, stats, supply(b))
            old = Counter()
            with patch.object(frames, "ripple", ripple):
                assert got == original(b, data, pos, old)
            assert saved == data[pos:got[3]]
            assert gates == old["tag gates"]+old["length gates"] and tests == old["carry tests"]
            counts.update(old)
            stats[site] += 1
            stats[site+" lanes"] += len(got[2])
            return got
        return fetch

    class Tables(frames.TapeTables):
        def drain(self, *args):
            with patch.object(frames, "raw_row", via("raw")):
                return super().drain(*args)

        def scan(self, *args):
            with patch.object(frames, "raw_row", via("relay")):
                return super().scan(*args)

    def tree(edges, bags, totals, storage):
        before, initial = stats.copy(), storage.totals.copy()
        paid = charges.copy()
        start = totals.copy()
        run(edges, bags, totals, storage)
        local = totals-start
        delta, rows = stats-before, storage.totals-initial
        b = max(1, max(map(len, bags)))
        d = (7*b+1).bit_length()
        visits = local["candidate allowance"]
        assert delta["raw"] == delta["script"] == local["raw rows"] <= visits
        assert delta["relay"] == 2*rows["table rows"] <= 4*visits
        assert delta["tests"] == 2*d*(2*delta["raw"]+delta["relay"]) <= 12*d*visits
        assert delta["raw lanes"] == delta["script lanes"]
        row_limit = 5*b+10*b*d
        ports = 2*(delta["raw lanes"]+delta["relay lanes"])
        assert ports <= 2*row_limit*(delta["raw"]+delta["relay"]) <= 10*row_limit*visits
        sites = 2*(2*(1 << d)**2-1)
        work = sites+3*delta["tests"]+ports
        limit = 4*(2*(7*b+1))**2+(36*d+10*row_limit)*visits
        assert work <= limit
        bill = charges-paid
        assert bill["calls"] == 2*delta["raw"]+delta["relay"]+rows["insert probes"]
        assert bill["generation"] <= bill["allowance"]
        assert bill["gates"] == (rows["stack gates"]+rows["table gates"]+local["script gates"]
                                +rows["insert width gates"]+3*local["raw writer gates"])
        assert bill["serial"] <= 8*bill["gates"]
        charges.update(probes=rows["insert probes"], combined=work+bill["generation"]+bill["serial"])
        stats.update(trees=1, nodes=local["nodes"], visits=visits, allowance=12*d*visits,
                     ports=ports, sites=sites, work=work, limit=limit,
                     hits=rows["insert hits"], left=rows["left rows"], pairs=rows["right rows"])

    with (patch.object(frames, "raw_row", via("script")), patch.object(producer, "check", tree),
          patch.object(frames, "probe_record", inspect), patch.object(frames, "ripple", serial)):
        producer.main(Tables(Counter()))
    assert (stats["raw"], stats["hits"], stats["left"], stats["pairs"]) == (2042, 59, 21, 215)
    print("Dispatch traversal", stats)
    print("Combined table charges", charges)

    # A join can spend tests on the left even when no pair is visited.
    before = stats.copy()
    storage = Tables(Counter())
    left = frames.write(1, [((producer.slots.OFF,), ())])
    for _ in storage.scan(1, "left", left):
        assert not list(storage.scan(1, "right", frames.write(1, [])))
    assert stats-before == Counter({"relay": 2, "tests": 16,
                                    "relay lanes": 2*frames.admission.row_width(1, 0, 4)})
    print("Dispatch empty right", stats-before)


if __name__ == "__main__":
    cases()
    replay()
