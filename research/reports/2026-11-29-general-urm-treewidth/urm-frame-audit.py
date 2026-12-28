"""Generate both command tracks from a captured key and run the bit scanner.

Use complete bounded frames only. The producer, insertion, two child passes
and script/link checks are shared. Charge every occurrence even when two
keys have the same command tracks.
"""
from collections import Counter, deque
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from random import Random
from unittest.mock import patch


def audit(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


producer = audit("producer")
frames = producer.frames
execute = audit("memory").execute


@cache
def transfer(bits):
    """Use one growing unary cursor to build both reverse tracks."""
    writes, reads, cursor, blank = [], [], [], []
    work = 0
    for bit in bits:
        fresh = []
        while cursor:
            mark = cursor.pop()
            writes.append(mark)
            reads.append(mark)
            fresh.append(mark)
            work += 9
        writes.extend((0, 1, bit))
        reads.extend((0, 0, 0))
        fresh.append(1)
        cursor = fresh
        blank.append(0)
        work += 3+1+12+2+2+2
    work += 1

    # Restore reads first so that writes execute before the first read.
    code = deque()
    for stack in (reads, writes):
        while stack:
            code.appendleft(stack.pop())
            work += 5
        work += 1
    n = len(bits)
    distance = n*(n-1)//2
    assert len(code) == 2*(distance+3*n)
    # Validate even the inactive read data and the addresses of zero bits.
    source = iter(code)
    for write in (1, 0):
        for i, bit in enumerate(bits):
            for _ in range(i):
                assert next(source) == 1
            assert (next(source), next(source), next(source)) == (0, write, write & bit)
    assert next(source, None) is None
    memory, old, scan = execute(blank, code)
    assert scan == 30*distance+66*n+2
    answers = deque(old)
    while cursor:
        cursor.pop()
        previous = answers.popleft()
        assert previous == 0
        work += 5
    work += 1+scan
    assert bytes(memory) == bytes(answers) == bits
    assert work == 49*distance+123*n+6
    return bytes(memory), bytes(answers), work


def depth_marks(slots):
    """Halve on unary stacks until the remaining word is just its stop."""
    b = len(slots)
    seed, fuel, retained = [0, 1], [1], []
    work = 7
    while slots:
        mark = slots.pop()
        seed.extend((1,)*7)
        fuel.extend((1,)*7)
        retained.append(mark)
        work += 33
    depth = []
    while seed[-1]:
        fuel.pop()
        half, parity = [0], 0
        work += 10
        while seed.pop():
            work += 3
            parity ^= 1
            if not parity:
                half.append(1)
                work += 2
        work += 3
        depth.append(1)
        seed = half
    while fuel:
        fuel.pop()
        work += 3
    work += 4
    n = 7*b+1
    d = n.bit_length()
    assert len(depth) == d and len(retained) == b
    assert work == (33*b+7+sum(3*((n >> i)+1)+2*(n >> (i+1))+10 for i in range(d))
                    +3*(n-d)+4)
    return retained, depth, work


def capture(slots, tape, pos):
    """Only the second tag extends the field clock."""
    b = len(slots)
    retained, depth, work = depth_marks(slots)
    start, saved, edges = work, [], []
    for second in (False, True):
        while True:
            bit = tape[pos]
            pos += 1
            saved.append(bit)
            work += 5
            if not bit:
                break
            if second:
                edges.append(1)
                work += 2
    tags, v = len(saved), len(edges)
    clock = []

    def copy_depth():
        nonlocal depth, work
        fresh = []
        while depth:
            mark = depth.pop()
            fresh.append(mark)
            clock.append(mark)
            work += 7
        depth = fresh
        work += 1

    while retained:
        retained.pop()
        copy_depth()
        clock.extend((1, 1))
        work += 3+4
    work += 1
    while edges:
        edges.pop()
        for _ in range(3):
            copy_depth()
        clock.append(1)
        work += 3+2
    work += 1
    d = len(depth)
    while depth:
        depth.pop()
        work += 3
    work += 1
    width = len(clock)
    while clock:
        clock.pop()
        saved.append(tape[pos])
        pos += 1
        work += 7
    work += 1
    restored = deque()
    while saved:
        restored.appendleft(saved.pop())
        work += 5
    work += 1
    assert work-start == (5*tags+2*v+b*(7*d+8)+1+v*(3*(7*d+1)+5)+1
                          +3*d+1+7*width+1+5*len(restored)+1)
    return bytes(restored), pos, work


def reader(slots, tape, pos, stats, site):
    b = len(slots)
    consumed, retained = [], []
    renewal = 1
    while slots:
        mark = slots.pop()
        consumed.append(mark)
        retained.append(mark)
        renewal += 7
    key, end, front = capture(consumed, tape, pos)
    assert not consumed and retained == [1]*b and renewal == 7*b+1
    slots[:] = retained
    memory, copy, work = transfer(key)
    assert copy == tape[pos:end]
    n = len(key)
    limit = frames.keys.key_limit(b)
    budget = 64*limit*limit+224*limit+32
    allowance = budget+7*b+1
    payment = front+work+renewal
    assert n <= limit and front+work <= budget
    assert payment <= allowance
    stats[site] += 1
    stats.update(calls=1, bits=n, accesses=2*n, front=front, transfer=work,
                 total=front+work, budget=budget, renewal=renewal,
                 payment=payment, allowance=allowance)
    u, stop, rest = memory.partition(b"\0")
    v, final, payload = rest.partition(b"\0")
    assert stop and final and max(len(u), len(v)) <= 3*b
    return (len(u), len(v), payload, end), copy


def cases():
    for d in range(9):
        for bits in product((0, 1), repeat=d):
            transfer(bytes(bits))
    print("All bit strings through length eight", transfer.cache_info().misses)
    stats = Counter()
    rng = Random(59197)
    for b in range(5):
        slots = [1]*b
        for u, v in product(range(3*b+1), repeat=2):
            # Derive the width independently from two masks, endpoint pairs,
            # selection flags and the rank fields.
            d = max(7*b+1, b+u+v+1).bit_length()
            k = 2*b+v*(d+d)+v+(b+v)*d
            payload = bytes(rng.randrange(2) for _ in range(k))
            key = frames.tagged(u, v, payload)
            assert (len(key) == frames.keys.key_limit(b)) == (u == v == 3*b)
            prefix, suffix = b"\0\1\1", b"\1\0\1\1"
            tape = prefix+key+key+suffix
            pos = len(prefix)
            for _ in range(2):
                got, copy = reader(slots, tape, pos, stats, "adjacent")
                assert got == frames.raw_row(b, tape, pos, Counter())
                assert got == (u, v, payload, pos+len(key)) and copy == key
                pos = got[3]
            assert tape[pos:] == suffix
        assert slots == [1]*b
    print("Complete frames with repetitions", stats)
    # Cross 64, 128 and 256 in 7*b+1. Also check the depth routine alone
    # around larger powers of two without allocating a quadratic command tape.
    for i in range(9, 16):
        b = ((1 << i)-2)//7
        depth_marks([1]*b)
        depth_marks([1]*(b+1))
    larger = Counter()
    for b in (5, 8, 9, 18, 19, 36, 37):
        u, v = 3*b, 1
        k = 2*b+v+(b+3*v)*(7*b+1).bit_length()
        payload = bytes(i % 2 for i in range(k))
        key = frames.tagged(u, v, payload)
        got, copy = reader([1]*b, key+b"\1\1", 0, larger, "boundaries")
        assert got == (u, v, payload, len(key)) and copy == key
    print("Depth boundary frames", larger)


def replay():
    original, run, probe = frames.raw_row, producer.check, frames.probe_record
    stats = Counter()
    slots = []

    def via(site):
        def fetch(b, data, pos, counts):
            assert len(slots) == b
            got, _ = reader(slots, data, pos, stats, site)
            expected = original(b, data, pos, counts)
            assert got == expected
            return got
        return fetch

    def inspect(b, tape, pos, held, query, counts):
        if not tape[pos]:
            return probe(b, tape, pos, held, query, counts)
        assert len(slots) == b
        (_, _, _, end), copy = reader(slots, tape, pos+1, stats, "probes")
        expected = bytes(query)
        result = probe(b, tape, pos, held, query, counts)
        assert result == (int(copy == expected), end)
        assert bytes(query) == expected and held[pos+1:] == copy
        return result

    class Tables(frames.TapeTables):
        def drain(self, *args):
            with patch.object(frames, "raw_row", via("raw")):
                return super().drain(*args)

        def scan(self, *args):
            with patch.object(frames, "raw_row", via("relay")):
                return super().scan(*args)

    def tree(edges, bags, totals, storage):
        before, initial = stats.copy(), storage.totals.copy()
        start = totals.copy()
        b = max(1, max(map(len, bags)))
        slots[:] = [1]*b
        run(edges, bags, totals, storage)
        assert slots == [1]*b
        local = totals-start
        delta, rows = stats-before, storage.totals-initial
        assert delta["raw"] == delta["script"] == local["raw rows"]
        assert delta["relay"] == 2*rows["table rows"]
        assert delta["probes"] == rows["insert probes"]
        assert delta["calls"] == 2*(local["raw rows"]+rows["table rows"])+rows["insert probes"]
        assert delta["renewal"] == delta["calls"]*(7*b+1)
        assert delta["payment"] == delta["total"]+delta["renewal"] <= delta["allowance"]
        assert delta["allowance"] == delta["budget"]+delta["renewal"]
        stats.update(trees=1, nodes=local["nodes"], hits=rows["insert hits"])

    with (patch.object(frames, "raw_row", via("script")), patch.object(producer, "check", tree),
          patch.object(frames, "probe_record", inspect)):
        producer.main(Tables(Counter()))
    assert (stats["trees"], stats["nodes"], stats["raw"], stats["hits"]) == (13, 129, 2042, 59)
    print("Controller calls on producer inputs", stats)


if __name__ == "__main__":
    cases()
    replay()
