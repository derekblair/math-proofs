"""Carry the same seven writer heads from the first arity to release.

Compare loading finished banks on the old free sides with emitting nested
groups on those heads. All three runs start with identical stale bits.
The final run reuses the plain head for both field reversals, then consumes
the pile one marker or payload bit at a time. Producer keys are delimited
by the frame reader. Synthetic keys carry external lengths.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("spool", Path(__file__).with_name("urm-spool-audit.py"))
spool = module_from_spec(spec)
spec.loader.exec_module(spool)
spec = spec_from_file_location("frame", Path(__file__).with_name("urm-frame-audit.py"))
frame = module_from_spec(spec)
spec.loader.exec_module(frame)


class Head(spool.Stack):
    """The last byte on either side is closest to the boundary."""

    def __init__(self, meter, seed=b""):
        super().__init__(meter)
        self.free = bytearray(seed)
        self.reused = 0

    def push(self, bit):
        if self.free:
            self.free.pop()
            self.reused += 1
        super().push(bit)

    def pop(self):
        bit = super().pop()
        self.free.append(bit)
        return bit

    def load(self, cells):
        # Charge the producer's own bill once, outside this replay of its result.
        assert not self.cells and cells
        self.reused += min(len(self.free), len(cells))
        self.free = self.free[:max(0, len(self.free)-len(cells))]
        self.cells.extend(cells)


class PlainInput:
    """Feed consecutive frame reads from a head. Reader work is billed elsewhere."""

    def __init__(self, head):
        self.head = head
        self.start = len(head.free)
        self.extent = self.start+len(head.cells)
        self.pos = 0

    def pop(self):
        # Retain the actual bit under the head, leaving the writer meter alone.
        bit = self.head.cells.pop()
        self.head.free.append(bit)
        self.pos += 1
        assert len(self.head.cells)+len(self.head.free) == self.extent
        return bit

    def __getitem__(self, i):
        if isinstance(i, slice):
            # The frame harness compares its copy to the bits already read.
            assert i.step is None and i.stop == self.pos
            return self.head.free[self.start+i.start:self.start+i.stop]
        assert i == self.pos
        return self.pop()


def read_pile(head, predicted, stats, slots=None):
    tape = PlainInput(head)
    previous = head.free.copy()
    pile = head.cells[::-1]
    keys = iter(predicted)
    counts = Counter()
    while True:
        marker = tape.pop()
        counts["markers"] += 1
        if not marker:
            counts["stops"] += 1
            break
        first = tape.pos
        if slots is None:
            key = next(keys)
            assert bytes(tape.pop() for _ in key) == key
        else:
            b = len(slots)
            (_, _, _, end), actual = frame.reader(slots, tape, first, counts, "frames")
            assert end == tape.pos and slots == [1]*b
            assert actual == next(keys)
        counts["rows"] += 1
        counts["key_bits"] += tape.pos-first
    assert next(keys, None) is None and not head.cells and head.free == previous+pile
    assert tape.pos == counts["key_bits"]+counts["markers"] == len(pile)
    assert counts["markers"] == counts["rows"]+1
    if slots is not None:
        assert counts["frames"] == counts["rows"] and counts["bits"] == counts["key_bits"]
    stats.update({k: counts[k] for k in ("rows", "key_bits", "markers", "stops", "frames")})


def predicted_keys(groups, depth):
    """Read the group specification in pile order, independent of the writer."""
    for item in reversed(groups):
        if depth:
            yield from predicted_keys(item, depth-1)
        else:
            yield item[0]


def emit(bank, tmp, groups, depth, sample=None):
    """Reuse the actual items head through nested enters, seals and exits."""
    pile, rows, keys, items, acts = bank
    for tape in bank:
        assert not tape.cells
        tape.push(0)

    if sample:
        sample("init", 10)

    def visit(group, level):
        for item in reversed(group):
            if level:
                items.push(0)
                if sample:
                    sample("begin", 2)
                visit(item, level-1)
                assert items.cells[-1-len(item)] == 0
                items.header(acts)
                fee = 7*len(item)+9
            else:
                key, seed = item
                pile.tag(1)
                for field, dest in ((key, keys), (seed, acts)):
                    assert not tmp.cells
                    tmp.push(0)
                    for bit in field:
                        if dest is keys:
                            pile.tag(bit)
                        tmp.tag(bit)
                    tmp.pump(dest.tag)
                rows.push(1)
                fee = 17*len(key)+13*len(seed)+18
            items.push(1)
            if sample:
                sample("end" if level else "row", fee)

    visit(groups, depth)


class Writer:
    def __init__(self, seeds, stats):
        self.stats = stats
        self.seed = sum(map(len, seeds))
        self.meter = Counter(writes=1, moves=1)
        self.heads = [Head(self.meter, s) for s in seeds]
        self.archive, *self.bank, self.plain = self.heads
        self.archive.cells.append(0)  # Seed tails start below the initial stop.
        self.piles = []
        self.peak = 0
        self.boundary()

    def free(self):
        return sum(len(h.free) for h in self.heads)

    def boundary(self):
        assert all(not h.cells for h in self.heads[1:])
        a, f, price = len(self.archive.cells), self.free(), sum(self.meter.values())
        assert 2*a+f <= price+self.seed
        assert self.peak <= price+a+self.seed

    def write(self, groups, depth):
        # Each block's charge pays for growth between its boundary samples.
        # Pops retain cells and pushes can only increase physical extent.
        initial = previous = sum(self.meter.values())
        base = self.free()
        archive = len(self.archive.cells)
        size = base+archive
        reused = self.plain.reused
        high = size

        def sample(kind, fee):
            nonlocal previous, size, high
            after = sum(self.meter.values())
            assert after-previous == fee
            assert not self.plain.cells
            actual = self.free()+sum(len(h.cells) for h in self.heads)
            cap = actual if kind == "init" else size+fee
            assert actual <= cap <= base+archive+after-initial
            self.stats[kind] += 1
            high = max(high, cap)
            previous, size = after, actual

        emit(self.bank, self.plain, groups, depth, sample)
        assert self.free()+archive <= high
        self.peak = max(self.peak, high)
        self.stats["field_reused"] += self.plain.reused-reused
        self.stats["emission_peak"] = max(self.stats["emission_peak"], high)

    def close(self, reserve, predicted=None, slots=None):
        pile, rows, keys, items, acts = self.bank
        assert not self.plain.cells
        start = sum(len(h.cells) for h in self.heads)
        spent = len(pile.cells)+len(rows.cells)+len(items.cells)
        dirty = self.free()
        before = sum(h.reused for h in self.heads)
        tests = self.meter["tests"]
        rows.header(keys)
        items.header(acts)
        sealed = len(keys.cells)+len(acts.cells)
        keys.pump(self.archive.tag)
        first = len(self.archive.cells)
        acts.pump(self.archive.tag)
        self.plain.push(0)
        pile.pump(self.plain.push)
        live = start+sealed+first+len(self.archive.cells)+len(self.plain.cells)
        # The grouped route reserves all pre-load free sides. A nested
        # producer can additionally release cells from its items head.
        self.peak = max(self.peak, live+max(reserve, dirty))
        self.stats.update(closes=1, tests=self.meter["tests"]-tests,
                          reused=sum(h.reused for h in self.heads)-before)

        # A pop keeps the bit. A push overwrites or extends by one.
        # Thus the extent at the end dominates all intermediate extents.
        self.piles.append(self.plain.cells[::-1])
        if predicted is None:
            self.plain.free.extend(self.plain.cells[::-1])
            self.plain.cells.clear()
        else:
            read_pile(self.plain, predicted, self.stats, slots)
        assert self.free() <= dirty+spent+sealed+len(self.piles[-1])
        assert len(self.archive.cells)+self.free() <= live+dirty
        self.boundary()

    def release(self):
        before = sum(self.meter.values())
        dirty = self.free()
        size = len(self.archive.cells)
        reused = self.plain.reused
        self.archive.pump(self.plain.push)
        out = self.plain.cells[::-1]
        price = sum(self.meter.values())
        assert price == before+7*len(out)+3 and size == 2*len(out)+1
        assert self.peak <= price+self.seed
        extent = self.free()+len(out)
        assert extent <= dirty+size+len(out) <= before+self.seed
        self.stats.update(trees=1, writer=price, description=len(out),
                          release_reused=self.plain.reused-reused)
        self.stats["max_extent"] = max(self.stats["max_extent"], extent)
        self.stats["max_bound"] = max(self.stats["max_bound"], self.peak)
        return out, self.piles, self.meter


def compare(tree, mask, stats, expected, slots=None):
    seeds = [bytes((j+i) % 2 for j in range(3*i+5)) if mask >> i & 1 else b""
             for i in range(7)]
    loaded, nested, shared = (Writer(seeds, counts) for counts in stats)
    tmp = Head(nested.meter)

    def visit(node):
        children, groups = node
        for w in (loaded, nested, shared):
            w.archive.tag(bool(children))
            w.archive.tag(len(children) == 2)
            w.peak = max(w.peak, len(w.archive.cells)+w.free())
            w.boundary()
        for child in children:
            visit(child)
        before = nested.meter.copy()
        old, prior = loaded.free(), nested.free()
        emit(nested.bank, tmp, groups, len(children))
        shared.write(groups, len(children))
        assert shared.meter == nested.meter
        assert all(p.cells == q.cells for p, q in zip(nested.heads, shared.heads, strict=True))
        loaded.meter.update(nested.meter-before)
        for dest, src in zip(loaded.bank, nested.bank, strict=True):
            dest.load(src.cells)
        assert loaded.free() <= old
        loaded.close(old)
        nested.close(prior)
        shared.close(0, predicted_keys(groups, len(children)), slots)
        assert shared.archive.cells == nested.archive.cells
        assert shared.piles[-1] == nested.piles[-1] and shared.meter == nested.meter
        assert all(p.free == q.free for p, q in zip(nested.heads[:-1], shared.heads[:-1], strict=True))
        shared.stats["plain_differ"] += nested.plain.free != shared.plain.free
        assert loaded.archive.cells == nested.archive.cells
        assert loaded.piles[-1] == nested.piles[-1] and loaded.meter == nested.meter
        for i, (x, y) in enumerate(zip(loaded.heads, nested.heads, strict=True)):
            if i == 4:
                nested.stats["items_differ"] += x.free != y.free
            else:
                assert x.free == y.free

    visit(tree)
    grouped = loaded.release()
    actual = nested.release()
    assert grouped == actual == shared.release() == expected
    assert not tmp.cells
    nested.stats["max_temporary"] = max(nested.stats["max_temporary"], len(tmp.free))


def payloads():
    stats = Counter()
    head = Head(Counter(), b"\0\1\1")
    for n in range(9):
        for bits in product(range(2), repeat=n):
            word = bytes(bits)
            for keys in ((), (word,), (b"", word, word[::-1])):
                pile = b"".join(b"\1"+key for key in keys)+b"\0"
                head.load(pile[::-1])
                read_pile(head, keys, stats)
    assert not head.meter and stats["stops"] == 3*511 and stats["rows"] == 4*511
    print("Arbitrary payload reads", stats)


def synthetic():
    stats = Counter(), Counter(), Counter()
    leaf = ([], [])
    for sizes in product(range(4), repeat=3):
        groups = [[(bytes([j % 2])*i, bytes([i % 2])*j) for i in range(n)]
                  for j, n in enumerate(sizes)]
        tree = ([leaf, ([leaf], groups)], [[], groups[:1], groups[1:], []])
        expected = spool.spool(tree, b"")
        for mask in range(128):
            compare(tree, mask, stats, expected)
    assert stats[0]["trees"] == 8192 and stats[0]["closes"] == 32768
    assert stats[1]["items_differ"]
    assert stats[2]["stops"] == stats[2]["closes"] and stats[2]["rows"] == stats[2]["row"]
    print("Synthetic loaded, nested and shared", *stats)


def main():
    stats = Counter(), Counter(), Counter()
    original, produce = spool.compare, spool.producer.produce
    pending = []

    def capture(tree, b, *args):
        assert not pending
        pending.append([1]*b)
        return produce(tree, b, *args)

    def check(tree, tail, totals, expected):
        original(tree, tail, totals, expected)
        reference = spool.spool(tree, b"")
        assert reference[:2] == expected
        compare(tree, 0, stats, reference, pending.pop())

    with patch.object(spool.producer, "produce", capture), patch.object(spool, "compare", check):
        totals = spool.replay(True)
    assert not pending
    for counts in stats:
        assert (counts["trees"], counts["closes"], counts["tests"]) == (13, 129, 237808)
        assert counts["writer"] == totals["work"] == 5287671
        assert counts["description"] == 152043 and counts["release_reused"]
    assert stats[1]["items_differ"] == 80
    shared = stats[2]
    assert shared["rows"] == shared["frames"] == totals["emissions"] == 2042
    assert shared["stops"] == shared["closes"] and shared["key_bits"] == totals["key bits"]
    assert shared["markers"]+shared["key_bits"] == totals["pile"]
    print("Producer loaded, nested and shared", *stats)


if __name__ == "__main__":
    payloads()
    synthetic()
    main()
