"""Record names on the actual preorder pops. Drain the fifth tape without a
record count and substitute its output for the producer's list at the linker.
The reference tree, counts, depth and old pair list are only for comparisons.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("header", Path(__file__).with_name("urm-header-audit.py"))
header = module_from_spec(spec)
spec.loader.exec_module(header)
preorder = header.preorder
alloc = preorder.alloc


class Recorder(preorder.Machine):
    def run(self, d, b):
        assert d > 0
        self.width, self.last_node = d, 0
        self.tape = preorder.Head()
        return super().run(d, b)

    def pop(self, head):
        a = super().pop(head)
        if head is self.src:
            if self.nodes != self.last_node:
                self.last_node, self.record = self.nodes, []
            self.record.append(a)
            if self.record[:2] == [1, 1] and len(self.record) == 2+2*self.width:
                for bit in self.record[2:]:
                    self.tape.live.appendleft(bit)
                    self.tape.moves += 1
        return a

    def drain(self, stats):
        h, d, result = self.tape, self.width, deque()
        size = h.cells()
        assert size == h.moves and not h.free
        charge = 2*size
        while True:
            charge += 1
            if not h.live:
                break
            field = deque()
            for _ in range(d+d):
                a = h.live.popleft()
                field.appendleft(a)
                h.free.appendleft(a)
                h.moves += 1
                charge += 2
                assert h.cells() == size
            x, y = (bytes(field.popleft() for _ in range(d)) for _ in range(2))
            charge += d+d
            assert not field
            result.appendleft((x, y))
        assert h.moves == 2*size and size == 2*d*len(result)
        assert bytes(h.free) == b"".join(x+y for x, y in result)
        assert charge == 5*size+len(result)+1
        stats.update(trees=1, empty=not size, pairs=len(result), bits=size, extra=charge)
        stats["peak"] = max(stats["peak"], size)
        stats["five_heads"] = max(stats["five_heads"], self.peak+size)
        return list(result), charge


def reference(tree):
    _, fields, children = tree
    if len(fields) == 2:
        yield fields
    for child in children:
        yield from reference(child)


def replay(sessions):
    compare = preorder.compare
    stats, pending = Counter(), []

    def capture(bits, d, b, depth, *args, **kwargs):
        out, tail, ref, machine = compare(bits, d, b, depth, *args, **kwargs)
        pairs, extra = machine.drain(stats)
        tree, rest = preorder.setup.stamp.parse(bits, d, depth)
        assert tail == rest and pairs == list(reference(tree))
        assert machine.tape.cells() <= ref["inputs"] and extra <= 6*ref["inputs"]+1
        values = [(alloc.gate.value(x), alloc.gate.value(y)) for x, y in pairs]
        assert len(values) == ref["forward"]+ref["reversed"]
        stats.update(forward=ref["forward"], reversed=ref["reversed"])
        if sessions is not None:
            assert not pending
            pending.append(values)
        return out, tail, ref, machine

    with patch.object(preorder, "Machine", Recorder), patch.object(preorder, "compare", capture):
        if sessions is None:
            def translate(*args):
                return capture(*args, Counter())[:3]

            with patch.object(alloc, "translate", translate):
                alloc.main()
            assert stats["forward"] and stats["reversed"] and stats["empty"]
        else:
            producer = header.control.through.delivery.producer if sessions else header.setup.direct.prod
            read = producer.read

            def substitute(*args):
                tree, old, data, rest = read(*args)
                new = pending.pop()
                assert new == old
                stats.update(substitutions=1)
                return tree, new, data, rest

            with patch.object(producer, "read", substitute):
                header.replay(sessions)
            assert not pending and stats["substitutions"] == (9 if sessions else 13)
    assert stats["extra"] == 5*stats["bits"]+stats["pairs"]+stats["trees"]
    print("Endpoint tape", stats)


if __name__ == "__main__":
    for mode in (None, False, True):
        replay(mode)
