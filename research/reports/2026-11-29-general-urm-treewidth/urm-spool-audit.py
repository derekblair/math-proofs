"""Replay the paired writer using physical stacks of individual bits.

The producer and trial audits supply the groups in each enumeration order.
The stacks receive only the raw keys and seeds, never the list headers,
reference piles or description bytes. A separate formula prices the run.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch


spec = spec_from_file_location("trial", Path(__file__).with_name("urm-trial-audit.py"))
trial = module_from_spec(spec)
spec.loader.exec_module(trial)
producer = trial.producer
stream = producer.stream


class Stack:
    """The last cell pops first. A tag is tested, a data bit is copied."""

    def __init__(self, meter, tail=b""):
        self.meter = meter
        self.cells = bytearray(reversed(tail))

    def push(self, bit):
        self.cells.append(bit)
        self.meter["writes"] += 1
        self.meter["moves"] += 1

    def pop(self):
        self.meter["reads"] += 1
        self.meter["moves"] += 1
        return self.cells.pop()

    def more(self):
        self.meter["tests"] += 1
        return self.pop()

    def tag(self, bit):
        self.push(bit)
        self.push(1)

    def pump(self, put):
        while self.more():
            put(self.pop())
        assert not self.cells

    def header(self, body):
        body.tag(0)
        while self.more():
            body.tag(1)


def spool(tree, tail):
    meter = Counter()
    piles = []

    def fresh():
        tape = Stack(meter)
        tape.push(0)
        return tape

    def prepend(field, body):
        temp = fresh()
        for bit in field:
            temp.tag(bit)
        temp.pump(body.tag)

    archive = fresh()

    def visit(node):
        children, items = node
        archive.tag(bool(children))
        archive.tag(len(children) == 2)
        for child in children:
            visit(child)
        count, marks, pile, raw, actions = (fresh() for _ in range(5))

        def emit(group, depth):
            for item in reversed(group):
                if depth:
                    marks.push(0)
                    emit(item, depth-1)
                    marks.header(actions)
                else:
                    key, seed = item
                    pile.tag(1)
                    temp = fresh()
                    for bit in key:
                        pile.tag(bit)
                        temp.tag(bit)
                    temp.pump(raw.tag)
                    prepend(seed, actions)
                    count.push(1)
                marks.push(1)

        emit(items, len(children))
        count.header(raw)
        marks.header(actions)
        assert not count.cells and not marks.cells
        raw.pump(archive.tag)
        actions.pump(archive.tag)
        output = Stack(meter, tail)
        output.push(0)
        pile.pump(output.push)
        piles.append(output.cells[::-1])

    visit(tree)
    result = Stack(meter, tail)
    archive.pump(result.push)
    return result.cells[::-1], piles, meter


def compare(tree, tail, totals, expected=None):
    """Build a list reference and predict the charge before the stack run."""
    stats, piles = Counter(), []

    def visit(node):
        children, items = node
        stats["nodes"] += 1
        prefix = bytes((bool(children), len(children) == 2)) + b"".join(map(visit, children))
        keys = []

        def describe(group, depth):
            header = producer.unary(len(group))
            if depth:
                stats["groups"] += len(group)
                return header + b"".join(describe(g, depth-1) for g in group)
            for key, seed in group:
                keys.append(key)
                stats["key bits"] += len(key)
                stats["seed bits"] += len(seed)
            return header + b"".join(seed for _, seed in group)

        actions = describe(items, len(children))
        stats["emissions"] += len(keys)
        piles.append(b"".join(b"\1"+k for k in reversed(keys))+b"\0")
        return prefix + producer.unary(len(keys)) + b"".join(keys) + actions

    script = visit(tree)
    if expected is not None:
        assert (script, piles) == expected
    d, e, g = stats["nodes"], stats["emissions"], stats["groups"]
    k, s = stats["key bits"], stats["seed bits"]
    assert len(script) == 4*d+2*e+2*g+k+s
    result, actual, meter = spool(tree, tail)
    assert result == script+tail
    assert actual == [p+tail for p in piles]
    assert meter["moves"] == meter["reads"]+meter["writes"]
    work = sum(meter.values())
    assert work == 5+89*d+71*e+50*g+40*k+29*s
    assert work <= 40*len(script)+5
    totals.update(stats)
    totals.update(meter)
    totals.update(trees=1, work=work, description=len(script), pile=sum(map(len, piles)))


def check_heads():
    """Start each head at its first free cell. Popping leaves the old data intact."""
    def words(n):
        return [bytes(xs) for k in range(n+1) for xs in product(range(2), repeat=k)]

    def tagged(bits):
        return bytes(b for x in bits for b in (1, x))

    tails = words(2)
    dirt = (b"", b"\0\1\1", b"\1\0"*6)
    counts = Counter()
    for mode in ("plain", "marked", "marks"):
        unary = mode == "marks"
        fields = [b"\1"*n for n in range(6)] if unary else words(5)
        for xs in fields:
            packet = (xs if unary else tagged(xs))+b"\0"
            output = xs[::-1] if mode == "plain" else tagged(xs[::-1])
            for a, b, garbage, scratch in product(tails, tails, dirt, dirt):
                src = stream.HeaderTape(b"", (packet+a)[::-1]+garbage)
                src.head = len(packet)+len(a)
                dst = stream.HeaderTape(b[::-1], scratch)
                while True:
                    flag = src.pop()
                    src.stats["tests"] += 1
                    if not flag:
                        break
                    dst.push(1 if unary else src.pop())
                    if mode != "plain":
                        dst.push(1)
                assert src.head == len(a) and src.cells == (packet+a)[::-1]+garbage
                assert dst.head == len(output)+len(b)
                assert dst.cells == (output+b)[::-1]+scratch[len(output):]
                assert src.stats == Counter(reads=len(packet), left=len(packet), tests=len(xs)+1)
                assert dst.stats == Counter(writes=len(output), right=len(output))
                work = sum(src.stats.values())+sum(dst.stats.values())
                assert work == (9 if mode == "marked" else 7)*len(xs)+3
                counts[mode] += 1
    print("Two-head transfers", counts)


def synthetic():
    leaf = ([], [])
    totals = Counter()
    for sizes in product(range(4), repeat=3):
        groups = [[(bytes((i % 2,))*i, bytes((j % 2, 0, 1))[:i])
                   for i in range(size)] for j, size in enumerate(sizes)]
        # Exercise both levels of nested stops, repeated keys and empty fields.
        tree = ([leaf, ([leaf], groups)], [[], groups[:1], groups[1:], []])
        for n in range(6):
            for bits in product(range(2), repeat=n):
                compare(tree, bytes(bits), totals)
    assert totals["trees"] == 64*63
    print("Nested spool and suffix cases", totals["trees"])


def replay(lex):
    """Observe the producer's send/nest calls before the list writer seals them."""
    totals = Counter()
    records = []
    piles = []

    class Capture:
        def __init__(self):
            self.items = []
            self.writer = stream.Block()

        def send(self, key, seed):
            self.items.append((key, seed))
            self.writer = self.writer.send(key, seed)
            return self

        def nest(self, group):
            self.items.append(group.items)
            self.writer = self.writer.nest(group.writer)
            return self

        def node(self, children):
            records.append(self.items)
            piles.append(stream.flush(self.stack, stream.STOP)[0])
            return self.writer.node(children)

        @property
        def stack(self):
            return self.writer.stack

    def case(edges, bags):
        q = max((x for bag in bags for x in bag), default=-1)+1
        tree = producer.link.radix.normalize(q, edges, bags, [None]+[0]*(len(bags)-1))
        b = max(1, max(len(node.bag) for node in tree))
        maps = producer.link.radix.fiber.schedule(tree, b)
        m, v, s = len(edges), max(1, q.bit_length()), max(1, len(edges).bit_length())+8
        lead = producer.outline(tree, maps, v, len(tree)-1)
        bits = lead + bytes(q*(q+1)//2*(4+s))
        parsed, _, _, rest = producer.read(bits, q, b, v, s, len(tree))
        assert not rest
        records.clear()
        piles.clear()
        script, _ = producer.produce(parsed, b, v, s, m, Counter())
        events = iter(records)

        def attach(node):
            return [attach(c) for c in node[1]], next(events)

        captured = attach(parsed)
        assert next(events, None) is None
        compare(captured, b"\1\0\1"+lead, totals, (script, piles))

    def measured(b, op, states, stats):
        return trial.measured(b, op, states, stats, lex)

    watch = SimpleNamespace(Block=Capture, flush=stream.flush, MARK=stream.MARK, STOP=stream.STOP)
    with patch.object(producer, "trials", measured), patch.object(producer, "stream", watch):
        case([], [()])
        pairs = list(combinations(range(3), 2))
        for mask in range(1 << len(pairs)):
            case([e for i, e in enumerate(pairs) if mask >> i & 1], [range(3)])
        case([(0, 1), (0, 2), (0, 3)], [range(4)])
        case([(0, 1), (2, 3)], [(), (0, 1), (2, 3)])
        case([(0, 2), (1, 2), (0, 3), (1, 3)], [(0, 1), (0, 1, 2), (0, 1, 3)])
        case([(0, 1), (0, 2), (0, 3)], [(0,), (0, 1), (0, 2), (0, 3)])
    assert (totals["trees"], totals["nodes"], totals["emissions"]) == (13, 129, 2042)
    assert (totals["groups"], totals["description"], totals["pile"]) == (2164, 152043, 81499)
    print("Array spool" if lex else "Gap spool", totals)
    return totals


if __name__ == "__main__":
    check_heads()
    synthetic()
    array = replay(True)
    gap = replay(False)
    assert array == gap
