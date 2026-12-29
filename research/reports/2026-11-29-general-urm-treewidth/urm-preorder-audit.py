"""Read named bits in preorder, save banks only at joins and prepend in one turn.

The machine sees neither a tree nor its size. The reference parser measures
pending rights independently. The four-head peak excludes circuit registers,
temporary words, address buses and circuit internals. Seek and store share
the reference circuits, and the downstream walks reuse the setup harness.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("source", Path(__file__).with_name("urm-source-audit.py"))
source = module_from_spec(spec)
spec.loader.exec_module(source)
setup = source.setup
alloc, fine, control = setup.stamp.alloc, setup.fine, setup.control
reference = alloc.translate


class Head:
    def __init__(self, live=b"", free=b""):
        self.live, self.free = deque(live), deque(free)

    def cells(self):
        return len(self.live)+len(self.free)


class Machine:
    def __init__(self, bits, f, g):
        self.src, self.rev, self.saved = Head(bits, f), Head(), Head(free=g)
        self.active = Head()
        self.peak = self.work = self.nodes = self.probes = self.calls = self.joins = 0
        self.overwrites = self.nested = self.changed = 0
        self.sample()

    def sample(self):
        size = self.src.cells()+self.rev.cells()+self.saved.cells()+self.active.cells()
        assert size >= self.peak
        self.peak = size

    def push(self, head, bit):
        if head.free:
            head.free.popleft()
            self.overwrites += 1
        head.live.appendleft(bit)
        self.work += 2
        self.sample()

    def pop(self, head):
        bit = head.live.popleft()
        head.free.appendleft(bit)
        self.work += 2
        self.sample()
        return bit

    def address(self, bus):
        self.calls += 1
        for bit in bus:
            self.probes += 1
            self.work += 4
            if bit:
                break
            self.push(self.rev, 1)
        self.work += 1
        self.push(self.rev, 0)

    def run(self, d, b):
        assert b >= 1
        circuit = alloc.gate.Gates()
        empty = [0]*(d+1)
        bank, width = [empty]*b, b*(d+1)
        shadow = []  # Comparisons only. Control tests the physical head.

        def header():
            bit = self.pop(self.src)
            self.push(self.rev, bit)
            return bit

        def word():
            return [self.pop(self.src) for _ in range(d)]

        def tag(key):
            bus = alloc.address(circuit, bank, key)
            self.address(bus)
            return bus

        def write_active(rows):
            for row in rows:
                for bit in row:
                    self.push(self.active, bit)
            assert self.active.cells() == len(self.active.live) == width

        write_active(bank)
        while True:
            # Decode the actual tape, even at a leaf. Check against the previous circuit output.
            bits = [self.pop(self.active) for _ in range(width)][::-1]
            self.work += width
            rows = [bits[i:i+d+1] for i in range(0, width, d+1)]
            assert rows == bank and not self.active.live
            bank = rows
            self.nodes += 1
            self.work += 1
            a, c = header(), header()
            if a and c:
                x, y = word(), word()
                tag(x)
                tag(y)
                for bit in x+y:
                    self.push(self.rev, bit)
            elif a:
                drop, x = header(), word()
                bus = tag(None if drop else x)
                new = [1, *x] if drop else empty
                bank = [alloc.layout.push(circuit, bit, new, row)
                        for bit, row in zip(bus, bank, strict=True)]
            elif c:
                self.joins += 1
                if shadow:
                    self.nested += 1
                    self.changed += bank != shadow[-1]
                shadow.append(bank)
                for row in bank:
                    for bit in row:
                        self.push(self.saved, bit)
            elif self.saved.live:
                bits = [self.pop(self.saved) for _ in range(width)]
                bits.reverse()
                bank = [bits[i:i+d+1] for i in range(0, width, d+1)]
                self.work += width
                assert bank == shadow.pop()
            else:
                assert not shadow
                write_active([empty]*b)
                break
            write_active(bank)
        self.work += circuit.count
        return circuit.count

    def turn(self):
        while self.rev.live:
            self.work += 1
            self.push(self.src, self.pop(self.rev))
        self.work += 1
        self.sample()


def pending(tree):
    _, fields, children = tree
    if not children:
        return 0, 0
    height, calls = pending(children[0])
    if fields:
        return height, calls+len(fields)
    other, more = pending(children[1])
    return max(height+1, other), calls+more


def compare(bits, d, b, depth, totals, f=b"", g=b""):
    machine = Machine(bits, f, g)
    gates = machine.run(d, b)
    outline, tail, ref = reference(bits, d, b, depth)
    tree, rest = setup.stamp.parse(bits, d, depth)
    height, calls = pending(tree)
    x, y, n, j, p = ref["inputs"], len(outline), ref["nodes"], ref["tag probes"], b*(d+1)
    assert machine.nodes == n and machine.joins == ref["joins"]
    assert gates == ref["gates"] and machine.probes == j and machine.calls == calls
    assert bytes(machine.rev.live) == outline[::-1] and not machine.rev.free
    assert bytes(machine.src.live) == rest == tail == bits[x:]
    spent = bytes(bits[:x][::-1])+f
    assert bytes(machine.src.free) == spent
    assert not machine.saved.live and machine.saved.cells() == max(len(g), p*height)
    traffic = (2+5*n)*p
    assert machine.work == 2*x+n+gates+4*j+2*y+calls+5*p*ref["joins"]+traffic
    machine.turn()
    tape = bytes(machine.src.live)
    assert tape == outline+tail and bytes(machine.src.free) == spent[y:]
    assert not machine.rev.live and bytes(machine.rev.free) == outline
    assert machine.work == 2*x+n+gates+4*j+7*y+calls+5*p*ref["joins"]+1+traffic
    assert machine.peak == p+y+len(tail)+max(x+len(f), y)+max(len(g), p*height)
    totals.update(trees=1, inputs=x, outline=y, nodes=n, gates=gates, probes=j,
                  addresses=calls, joins=machine.joins, nested=machine.nested,
                  changed=machine.changed, saved=p*machine.joins, active=traffic, work=machine.work,
                  dirty=bool(f or g), overwrites=machine.overwrites, growth=y > len(spent))
    totals["height"] = max(totals["height"], height)
    totals["peak"] = max(totals["peak"], machine.peak)
    return bytearray(tape[:y]), tape[y:], ref, machine


def synthetic():
    count = 0
    for bus in setup.fork.words(9):
        run = Machine(b"", b"", b"")
        run.address(bus)
        misses = bus.index(1) if 1 in bus else len(bus)
        assert bytes(run.rev.live) == alloc.producer.unary(misses)[::-1]
        assert run.probes == min(len(bus), misses+1)
        assert run.work == 4*run.probes+2*(misses+1)+1
        count += 1
    print("Forward address buses", count)

    totals = Counter()

    def normalized(*args):
        return compare(*args, totals)[:3]

    with patch.object(alloc, "translate", normalized):
        alloc.main()
    assert totals["trees"] == 166 and totals["joins"] and totals["growth"]
    print("Normalized trees", totals)

    totals.clear()
    # Keep one live row, replacing its name before each deeper join.
    # The other child must receive the outer name even after a long descent.
    for level, d, b, left in product((1, 2, 4, 8), (1, 2, 5), (1, 2, 5), (False, True)):
        def build(i):
            name = bytes(alloc.gate.wires(d, i % (1 << d)))
            insert = bytes([1, 0, 1])+name
            erase = bytes([1, 0, 0])+name
            leaf = erase+bytes([0, 0])
            if i == level:
                return insert+leaf
            inner = erase+build(i+1)
            return insert+bytes([0, 1])+(inner+leaf if left else leaf+inner)

        src = build(0)
        long = bytes([1, 0, 0, 1])*(b*(d+1)*level//4+1)
        for tail, f, g in product((b"", src, bytes([1, 1, 0])), (b"", b"\1", long),
                                  (b"", b"\0", long)):
            compare(src+tail, d, b, len(src), totals, f, g)
    assert totals["height"] == 8 and totals["nested"] == totals["changed"] > 0
    print("Nested bank replacements", totals)


def replay(sessions):
    producer = control.through.delivery.producer if sessions else setup.direct.prod
    allocator = control.through.delivery.allocation if sessions else setup.direct.slot.allocation
    read = producer.read
    totals, steps = Counter(), Counter()
    pending_input, ready, generated = [], [], []
    slot = setup.direct.slot
    split, head = slot.split, slot.head

    def tagged(bits, stale, stats):
        t = bits.index(0)
        h, cost, cap = source.add_tag(((1,)*t, ()), (tuple(bits[t+1:]), tuple(stale)))
        assert bytes(h[0]) == bits and not generated
        heads = []

        def capture(*args):
            heads.append(head(*args))
            return heads[-1]

        with patch.object(slot, "head", capture):
            result = split(*h, stats)
        live, free = slot.snapshot(heads[0])
        assert bytes(live) == result[0]
        generated.append((bytes(free), cost, cap))
        return result

    def translate(bits, d, b, depth):
        free, cost, cap = generated.pop()
        out, tail, ref, run = compare(bits, d, b, depth, totals, f=free)
        assert not pending_input and not ready
        pending_input.append((run, cost, cap))
        totals["allocation"] += sum(ref[k] for k in ("inputs", "gates", "tag probes", "outputs"))
        return out, tail, ref

    def reader(bits, q, b, d, s, depth):
        run, cost, cap = pending_input.pop()
        w, paid, reserve = source.count(q, totals)
        start = (w, setup.fork.BLANK, setup.fork.BLANK, setup.fork.BLANK)
        out, ticks, fee, gates = setup.fork.run("one", start, 4*d, set())
        clock, space = out[1][0], sum(map(setup.fork.cells, out))
        assert out[0] == w and clock == (1,)*d
        assert (ticks, fee, gates, space) == (8*d+3, 18*d+3, 0, 4*d)
        totals.update(clock_work=fee, source_work=paid+cost)
        totals["reserve"] = max(totals["reserve"], run.peak+space+cap+reserve+3*b*(d+1)+2*b+2*d)
        tape = bytes(run.src.live)
        assert tape == bits and d == len(clock)
        totals.update(setup=fee+run.work+paid+cost)
        totals["with_clock"] = max(totals["with_clock"], run.peak+space)
        ready.append((tape, clock))
        return read(tape, q, b, d, s, depth)

    def dispatch(bits, d, stats):
        tape, clock = ready.pop()
        assert tape == bits
        actual = fine.fine(tape, d, steps, clock=clock)
        for event, expected in zip(actual, fine.grouped(bits, d, stats), strict=True):
            assert event == expected
            yield event
        assert all(steps[k] == stats[k] for k in ("cases", "consumed", "work"))

    with patch.object(slot, "split", tagged), patch.object(allocator, "translate", translate), patch.object(producer, "read", reader), \
            patch.object(control, "dispatch", dispatch):
        control.replay(sessions)
    assert not pending_input and not ready and not generated
    assert totals["trees"] == steps["cases"] == (9 if sessions else 13)
    assert totals["outline"] == steps["consumed"]
    assert totals["allocation"] == (3862 if sessions else 9522)
    assert totals["setup"] == totals["work"]+totals["clock_work"]+totals["source_work"]
    assert steps["work"] == (5249 if sessions else 9960)
    print("Named walks" if sessions else "Direct fixtures", totals, "controller", steps)


if __name__ == "__main__":
    synthetic()
    replay(False)
    replay(True)
