"""Replace the endpoint array in dense marking and recover the linker size.

Use the preorder machine, halver, bit-turn controller, grouped gates and
interpreter from the earlier replays. Reference pairs and sizes are used
only to compare results. The dense rows and bank switches remain grouped.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations_with_replacement, product
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("endpoint", Path(__file__).with_name("urm-endpoint-audit.py"))
endpoint = module_from_spec(spec)
spec.loader.exec_module(endpoint)
header, preorder, alloc = endpoint.header, endpoint.preorder, endpoint.alloc
fork, gate, layout = header.fork, alloc.gate, alloc.layout


def recover(tally, stats):
    """Tap the actual binary return from the turn in the halving replay."""
    run, output, costs = fork.run, [], Counter()

    def tap(*args, **kwargs):
        result = run(*args, **kwargs)
        if kwargs.get("turn"):
            output.append(result[0][1])
        return result

    with patch.object(fork, "run", tap):
        # The old harness also checks a fork of the output. Only conversion
        # and our physical read are part of the node count charge.
        source, _, peak, _ = header.convert(bytes(tally.live), (), (), (), costs)
    assert not source[0] and len(output) == 1
    word = preorder.Head(*output.pop())
    register, charge = deque(), costs["conversion"]
    width, initial = len(word.live), word.cells()
    while True:
        charge += 1
        if not word.live:
            break
        bit = word.live.popleft()
        word.free.appendleft(bit)
        register.appendleft(bit)
        charge += 3
        assert word.cells() == initial
        assert len(word.live)+len(register) == width
        assert charge+4*len(word.live) == costs["conversion"]+4*width
    n, d = 0, len(register)
    for bit in register:
        n = 2*n+bit
    assert bytes(tally.live) == header.tag(n) and not tally.free
    assert d == max(1, n.bit_length()) and bytes(word.free)[:d] == bytes(register)
    assert charge == 8*n-5*sum(register)+17*d+4 <= 25*n+21
    assert peak == n+1+max(n//2+1, d)+d and peak+d <= 4*n+4
    assert tally.moves == n+1
    stats.update(counters=1, nodes=n, tally=2*tally.moves, conversion=costs["conversion"],
                 read=4*d+1, count_work=charge+2*tally.moves)
    stats["count_peak"] = max(stats["count_peak"], peak+d)
    return n


def push(head, bit):
    if head.free:
        head.free.popleft()
    head.live.appendleft(bit)
    head.moves += 1


class Column:
    def __init__(self, v):
        self.v = v
        self.input_bits, self.count_cost = None, None
        self.src, self.dst = preorder.Head(), preorder.Head()
        self.gates = gate.Gates()

    def append(self, x, y):
        for bit in layout.orient(self.gates, self.v, (x, y)):
            push(self.src, bit)

    def scan(self, query, stats):
        """The return turn overwrites all stale cells on the source."""
        v, src, dst = self.v, self.src, self.dst
        w, size = 2*v, src.cells()
        before, scratch = header.snapshot(src), header.snapshot(dst)
        assert not before[1] and not scratch[0]
        assert len(scratch[1]) <= size
        hit = charge = records = 0
        gates = self.gates.count
        while True:
            charge += 1
            if not src.live:
                break
            field = deque()
            for _ in range(w):
                bit = src.live.popleft()
                src.free.appendleft(bit)
                charge += 2
                assert src.cells() == size
                field.appendleft(bit)
                charge += 1
                assert len(field) <= w
            equal = layout.equal(self.gates, field, query, 1)
            hit = self.gates.either(equal, hit)
            for bit in reversed(field):
                push(dst, bit)
                charge += 2
                assert dst.cells() <= size
            records += 1
        assert size == w*records and src.cells() == dst.cells() == size
        assert bytes(src.free) == bytes(dst.live) == bytes(before[0][::-1])
        assert not dst.free
        start = fork.BLANK, header.snapshot(src), fork.BLANK, header.snapshot(dst)
        out, steps, fee, extra = fork.run("copy", start, 2*size, set(), turn=True)
        assert (steps, fee, extra) == (2*size+1, 5*size+1, 0)
        self.src, self.dst = preorder.Head(*out[1]), preorder.Head(*out[3])
        assert out[1] == before and out[3] == ((), before[0])
        assert charge+fee == 10*size+records+2
        assert self.gates.count-gates == records*(2*w+2)
        stats.update(rows=1, hits=hit, comparisons=records, scanned=size,
                     membership=self.gates.count-gates, traffic=charge+fee,
                     reused=len(scratch[1]), empty_rows=not records)
        stats["pair_peak"] = max(stats["pair_peak"], 2*size)
        return hit

    def check(self, raw, stats):
        expected = bytes(b for pair in raw for b in layout.tag(self.v, pair))
        assert bytes(self.src.live) == expected[::-1] and not self.src.free
        assert self.gates.count == len(raw)*12*self.v
        assert self.src.moves == len(expected) and self.dst.cells() == 0
        stats.update(cases=1, empty=not raw, pairs=len(raw), bits=len(expected),
                     capture=2*self.src.moves, orientation=self.gates.count,
                     descending=sum(x > y for x, y in raw))


class Recorder(preorder.Machine):
    def run(self, d, b):
        self.tally, self.column = preorder.Head(), Column(d)
        push(self.tally, 0)
        return super().run(d, b)

    def pop(self, head):
        bit = super().pop(head)
        # Restoring the last active-bank bit starts exactly one dispatch.
        if head is self.active and not head.live:
            push(self.tally, 1)
            self.field = []
        if head is self.src:
            self.field.append(bit)
            d = self.column.v
            if self.field[:2] == [1, 1] and len(self.field) == 2+2*d:
                self.column.append(gate.value(self.field[2:2+d]), gate.value(self.field[2+d:]))
        return bit


def mark(column, q, stats):
    size = column.src.cells()
    count = size//(2*column.v)
    rows = q*(q+1)//2
    # Even when the replay uses a synthetic tail, the smallest valid
    # dense suffix has at least six bits per position.
    if column.input_bits is not None:  # Standalone column tests have no tree.
        lower = column.input_bits+6*rows
        price = column.count_cost+8*size+rows*(12*size+3*count+2)
        assert price <= 17*lower*lower+23
    before = stats["traffic"]+stats["membership"]
    for pair in combinations_with_replacement(range(q), 2):
        code = layout.tag(column.v, pair)
        yield column.scan(code, stats), code, pair
    assert stats["traffic"]+stats["membership"]-before == rows*(12*size+3*count+2)


def pack(column, q, m, s, dense, stats):
    """Feed the measured flags through the same grouped compaction switches."""
    rows = list(mark(column, q, stats))
    assert len(rows) == len(dense)
    w, g, circuit = 2*column.v, len(dense)-m, gate.Gates()
    tags, bank, lo, hi, prefix = [0]*(m*w), [0]*(m*(s+2)), [0]*m, [0]*m, [0]*g
    for hit, code, pair in reversed(rows):
        row = dense[pair]
        tags = layout.push(circuit, hit, code, tags)
        bank = layout.push(circuit, hit, row[:-2], bank)
        lo = layout.push(circuit, hit, [row[-2]], lo)
        hi = layout.push(circuit, hit, [row[-1]], hi)
        prefix = layout.push(circuit, circuit.xor(hit, 1), [row[0]], prefix)
    assert circuit.count == len(dense)*(1+3*(m*(w+2+s+2)+g))
    return [tags[i:i+w] for i in range(0, len(tags), w)], prefix+bank, lo, hi


def report(name, stats):
    assert stats["traffic"] == 10*stats["scanned"]+stats["comparisons"]+2*stats["rows"]
    assert stats["membership"] == 2*(stats["scanned"]+stats["comparisons"])
    assert stats["orientation"] == 6*stats["bits"]
    assert stats["capture"] == 2*stats["bits"]
    assert stats["tally"] == 2*(stats["nodes"]+stats["counters"])
    stats["moves_and_control"] = stats["count_work"]+stats["capture"]+stats["traffic"]
    stats["edge_charge"] = stats["moves_and_control"]+stats["orientation"]+stats["membership"]
    assert stats["edge_charge"] == (stats["count_work"]+8*stats["bits"]+
                                    12*stats["scanned"]+3*stats["comparisons"]+2*stats["rows"])
    print(name, stats)


def synthetic():
    z = Counter()
    for n in [0, 1, *(2**k+a for k in range(1, 13) for a in (-1, 0, 1))]:
        tape = preorder.Head()
        push(tape, 0)
        for _ in range(n):
            push(tape, 1)
        assert recover(tape, z) == n
    print("Node counts at binary boundaries", z)
    stats = Counter()
    for q in range(3):
        for length in range(4):
            for raw in product(product(range(q), repeat=2), repeat=length):
                column = Column(max(1, q.bit_length()))
                for x, y in raw:
                    column.append(x, y)
                column.check(raw, stats)
                expected = {tuple(sorted(p)) for p in raw}
                for hit, _, p in mark(column, q, stats):
                    assert hit == (p in expected)
                stats.update(duplicates=len(expected) < length)
    assert stats["duplicates"] and stats["descending"] and stats["empty_rows"]
    report("Synthetic dense marks", stats)
    # A partially filled stale side is also legal at the first probe.
    stats = Counter()
    for v in range(1, 10):
        top = (1 << v)-1
        raw = [(top, 0), (top, top), (0, top)]
        for stale in range(6*v+1):
            column = Column(v)
            for x, y in raw:
                column.append(x, y)
            column.check(raw, stats)
            column.dst = preorder.Head(free=[i % 2 for i in range(stale)])
            assert column.scan(layout.tag(v, (0, top)), stats)
            assert not column.scan(layout.tag(v, (0, 0)), stats)
    report("Dirty scratch and full-width words", stats)


def replay(sessions):
    compare, stats, pending = preorder.compare, Counter(), []

    def capture(bits, d, b, depth, *args, **kwargs):
        out, tail, ref, machine = compare(bits, d, b, depth, *args, **kwargs)
        before = stats["count_work"]
        n = recover(machine.tally, stats)
        machine.column.count_cost = stats["count_work"]-before
        machine.column.input_bits = ref["inputs"]
        assert n == ref["nodes"] == depth
        tree, rest = header.setup.stamp.parse(bits, d, n)
        assert rest == tail
        raw = [(gate.value(x), gate.value(y)) for x, y in endpoint.reference(tree)]
        machine.column.check(raw, stats)
        assert 2*n+machine.column.src.cells() <= ref["inputs"]
        assert not pending
        pending.append((n, b, machine.column, raw))
        return out, tail, ref, machine

    with patch.object(preorder, "Machine", Recorder), patch.object(preorder, "compare", capture):
        if sessions is None:
            check = alloc.check

            def checked(q, *args):
                def translate(*xs):
                    out = capture(*xs, Counter())
                    _, _, column, raw = pending.pop()
                    expected = {tuple(sorted(p)) for p in raw}
                    for hit, _, p in mark(column, q, stats):
                        assert hit == (p in expected)
                    return out[:3]

                with patch.object(alloc, "translate", translate):
                    check(q, *args)

            with patch.object(alloc, "check", checked):
                alloc.main()
            assert stats["cases"] == 166 and not pending
            report("Normalized dense marks", stats)
            return

        producer = header.control.through.delivery.producer if sessions else header.setup.direct.prod
        read, original = producer.read, producer.layout.layout
        parse, writer = producer.link.parse, producer.link.Writer

        def supply(bits, q, b, d, s, depth):
            n, slots, column, raw = pending[-1]
            assert n == depth and slots == b
            tree, old, data, rest = read(bits, q, b, d, s, n)
            assert raw == old
            # Direct fixtures end before layout, so compare their banks here.
            if not sessions:
                substitute(q, column, len(old), s, data, 1, Counter())
                pending.pop()
            return tree, column, data, rest

        def substitute(q, column, m, s, data, lanes, totals):
            assert lanes == 1 and column is pending[-1][2]
            packed = pack(column, q, m, s, data, stats)
            assert packed == original(q, pending[-1][3], m, s, data, lanes, totals)
            stats.update(banks=1)
            return packed

        def consume(tape, depth, b, v, s, m):
            n, slots, _, _ = pending[-1]
            assert n == depth and b == slots
            stats.update(parses=1)
            return parse(tape, n, b, v, s, m)

        def address(edges, s, v, width, counts):
            n, b, _, _ = pending.pop()
            actual = (3*n).bit_length()+producer.layout.attempt_bits(b)
            assert width == actual
            stats.update(widths=1)
            return writer(edges, s, v, actual, counts)

        with patch.object(producer, "read", supply), patch.object(producer.layout, "layout", substitute), \
                patch.object(producer.link, "parse", consume), patch.object(producer.link, "Writer", address):
            header.replay(sessions)
        assert not pending and stats["banks"] == stats["cases"] == (9 if sessions else 13)
        assert stats["parses"] == stats["widths"] == (9 if sessions else 0)
        report("Named dense marks" if sessions else "Fixture dense marks", stats)


if __name__ == "__main__":
    synthetic()
    for mode in (None, False, True):
        replay(mode)
