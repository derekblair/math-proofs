"""Consume dense fields and pair tags backwards on physical heads.

The old reader and layout provide comparison values. The new bank receives
the actual suffix from the allocator, a grouped tag generator and the
oriented edge tape. The five column switches and interpreter are shared.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations_with_replacement, product
from pathlib import Path
from random import Random
from unittest.mock import patch


spec = spec_from_file_location("streamed", Path(__file__).with_name("urm-streamed-mark-audit.py"))
streamed = module_from_spec(spec)
spec.loader.exec_module(streamed)
alloc, preorder, fork = streamed.alloc, streamed.preorder, streamed.fork
gate, layout = alloc.gate, alloc.layout


def pop_word(head, width):
    size = head.cells()
    register = deque()
    for _ in range(width):
        bit = head.live.popleft()
        head.free.appendleft(bit)
        register.appendleft(bit)
        head.moves += 1
        assert head.cells() == size
    return list(register)


def grouped_head(q, v, stats):
    """The reference generator can be replaced at the head boundary."""
    names = preorder.Head()
    source = alloc.producer.pair_tags(q, v)
    for code in source:
        for bit in code:
            streamed.push(names, bit)
    return names, len(source)


def reverse_bank(column, q, m, s, bits, stats, free=(), spare=()):
    """Use only the tag-head test to start or stop the next row."""
    d, v = len(bits), column.v
    capacity = d+len(free)+max(d, len(spare))
    heads = fork.BLANK, ((), spare), fork.BLANK, (tuple(bits), free)
    out, steps, turn, extra = fork.run("copy", heads, capacity, set(), turn=True)
    assert (steps, turn, extra) == (2*d+1, 5*d+1, 0)
    assert out[3] == ((), tuple(bits[::-1])+free)
    assert out[1] == (tuple(bits[::-1]), spare[d:])
    data = preorder.Head(*out[1])
    names, h = grouped_head(q, v, stats)
    w = 2*v
    assert h == q*(q+1)//2 and d == h*(s+4)
    t, writes = names.cells(), 2*names.moves
    assert t == h*w and writes == 2*t and not names.free
    forward = bytes(b for e in combinations_with_replacement(range(q), 2) for b in layout.tag(v, e))
    assert bytes(names.live) == forward[::-1]
    names.moves = 0
    g, circuit = h-m, gate.Gates()
    tags, bank, lo, hi, prefix = [0]*(m*w), [0]*(m*(s+2)), [0]*m, [0]*m, [0]*g
    # Count the five heads at the same instant. The original dense
    # source remains spent throughout. The edge scratch is fresh on
    # entry and never grows if the tag test fails immediately.
    def occupied():
        return (fork.cells(out[3])+names.cells()+data.cells()+
                column.src.cells()+column.dst.cells())

    e = column.src.cells()
    assert not column.dst.cells() and occupied() == capacity+t+e
    checks, before = 0, stats.copy()
    while True:
        checks += 1
        if not names.live:
            break
        code = pop_word(names, w)
        row = pop_word(data, s+4)
        # Independent slices check bit order and record alignment, including
        # the force and permit bits at the end of each socket record.
        i = h-checks
        assert bytes(code) == forward[i*w:(i+1)*w]
        assert bytes(row) == bits[i*(s+4):(i+1)*(s+4)]
        hit = column.scan(code, stats)
        tags = layout.push(circuit, hit, code, tags)
        bank = layout.push(circuit, hit, row[:-2], bank)
        lo = layout.push(circuit, hit, [row[-2]], lo)
        hi = layout.push(circuit, hit, [row[-1]], hi)
        prefix = layout.push(circuit, circuit.xor(hit, 1), [row[0]], prefix)
        assert occupied() == capacity+t+2*e
    assert occupied() == capacity+t+e+(e if h else 0)
    stats["five_peak"] = max(stats["five_peak"], occupied())
    assert not data.live and bytes(names.free) == forward
    assert tuple(data.free) == tuple(bits)+spare[d:]
    reads = 3*(names.moves+data.moves)+checks
    assert reads == 3*(t+d)+h+1 and checks == h+1
    assert turn+writes+reads == 8*d+5*t+h+2
    assert circuit.count == h*(1+3*(m*(w+s+4)+g))
    extent = column.src.cells()
    comparisons = stats["comparisons"]-before["comparisons"]
    assert comparisons*w == h*extent
    assert stats["membership"]-before["membership"] == comparisons*(2*w+2)
    assert stats["traffic"]-before["traffic"] == h*(10*extent+2)+comparisons
    stats.update(files=1, dense=d, tags=t, tests=checks, turn=turn, writes=writes,
                 reads=reads, bank_work=turn+writes+reads, switches=circuit.count,
                 generation=5*v*q, no_rows=not h, dirty=bool(free or spare))
    stats["bank_tape_peak"] = max(stats["bank_tape_peak"], capacity+t)
    return [tags[i:i+w] for i in range(0, len(tags), w)], prefix+bank, lo, hi


def check_case(column, q, raw, s, bits, stats, free=(), spare=()):
    """Compare both packed bits and each grouped gate count."""
    column.check(raw, stats)
    m = len({tuple(sorted(e)) for e in raw})
    prior = stats.copy()
    answer = reverse_bank(column, q, m, s, bits, stats, free, spare)
    dense = {e: list(bits[i*(s+4):(i+1)*(s+4)])
             for i, e in enumerate(combinations_with_replacement(range(q), 2))}
    costs = Counter()
    assert answer == layout.layout(q, raw, m, s, dense, 1, costs)
    assert costs["orientation gates"] == 12*column.v*len(raw)
    assert costs["membership gates"] == stats["membership"]-prior["membership"]
    assert costs["compaction gates"] == stats["switches"]-prior["switches"]


def finish(label, stats):
    assert stats["files"] == stats["cases"]
    assert stats["tests"] == stats["files"]+stats["rows"]
    assert stats["bank_work"] == (8*stats["dense"]+5*stats["tags"]+
                                  stats["rows"]+2*stats["files"])
    streamed.report(label, stats)


def synthetic():
    stats, rng = Counter(), Random(197)

    def exercise(q, raw, s, bits):
        column = streamed.Column(max(1, q.bit_length()))
        for pair in raw:
            column.append(*pair)
        # Vary both old free sides, including unused stale cells beyond
        # the entire dense input. The tag head always starts fresh.
        for size in (0, len(bits)//2, len(bits)+3):
            trial = streamed.Column(column.v)
            trial.src = preorder.Head(column.src.live)
            trial.src.moves = column.src.moves
            trial.gates.count = column.gates.count
            spare = tuple(rng.randrange(2) for _ in range(size))
            check_case(trial, q, raw, s, bits, stats, spare[::-1], spare)

    exercise(0, (), 2, b"")
    for x in product((0, 1), repeat=6):
        for raw in ((), ((0, 0),)):
            exercise(1, raw, 2, bytes(x))
    for count in range(4):
        for raw in product(product(range(2), repeat=2), repeat=count):
            s = 2+count
            exercise(2, raw, s, bytes(rng.randrange(2) for _ in range(3*(s+4))))
    assert stats["no_rows"] and stats["dirty"] and stats["descending"]
    finish("Synthetic reverse banks", stats)


def unused_edges():
    """The generic head bound also covers off-domain column inputs."""
    stats = Counter()
    for width in (1, 2, 3, 8, 17):
        for size in (1, 2, 7, 13):
            column = streamed.Column(width)
            raw = [(i % (1 << width), 0) for i in range(size)]
            for pair in raw:
                column.append(*pair)
            column.check(raw, stats)
            before = streamed.header.snapshot(column.src)
            assert reverse_bank(column, 0, 0, 2, b"", stats) == ([], [], [], [])
            assert streamed.header.snapshot(column.src) == before
            assert column.dst.cells() == 0
    assert stats["no_rows"] == 20 and not stats["comparisons"]
    finish("Nonempty columns with no tags", stats)


def normalized():
    """Give each normalized prefix a real dense suffix in place of the test tail."""
    stats, rng = Counter(), Random(197)
    check = alloc.check

    def checked(q, *args):
        def translate(bits, v, b, depth):
            tree, tail = streamed.header.setup.stamp.parse(bits, v, depth)
            raw = [(gate.value(x), gate.value(y)) for x, y in streamed.endpoint.reference(tree)]
            s = max(1, len(raw).bit_length())+8
            dense = bytes(rng.randrange(2) for _ in range(q*(q+1)//2*(s+4)))
            source = bits[:len(bits)-len(tail)]+dense
            out, suffix, ref, machine = preorder.compare(source, v, b, depth, Counter())
            assert suffix == dense
            assert streamed.recover(machine.tally, stats) == depth
            check_case(machine.column, q, raw, s, suffix, stats)
            return out, tail, ref

        with patch.object(alloc, "translate", translate):
            check(q, *args)

    with patch.object(preorder, "Machine", streamed.Recorder), patch.object(alloc, "check", checked):
        alloc.main()
    assert stats["files"] == 166 and stats["nodes"] == 2188
    finish("Normalized reverse banks", stats)


def replay(sessions):
    compare, report = preorder.compare, streamed.report

    def capture(*args, **kwargs):
        out, tail, ref, machine = compare(*args, **kwargs)
        machine.column.suffix = bytes(tail)
        return out, tail, ref, machine

    def packed(column, q, m, s, reference, stats):
        bits = column.suffix
        assert bits == bytes(bit for row in reference.values() for bit in row)
        return reverse_bank(column, q, m, s, bits, stats)

    def summary(label, stats):
        assert stats["files"] == stats["banks"] == (9 if sessions else 13)
        assert stats["tests"] == stats["rows"]+stats["files"]
        report(label.replace("dense marks", "reverse banks"), stats)

    with patch.object(preorder, "compare", capture), patch.object(streamed, "pack", packed), \
            patch.object(streamed, "report", summary):
        streamed.replay(sessions)


if __name__ == "__main__":
    synthetic()
    unused_edges()
    normalized()
    replay(False)
    replay(True)
