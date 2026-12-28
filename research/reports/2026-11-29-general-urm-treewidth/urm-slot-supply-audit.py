"""Split one unary prefix, then reuse its two slot tapes for an entire tree.

Pass the actual suffix to the earlier vertex-name translator and decode
the resulting outline. The dense input and table tails are preserved.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path


spec = spec_from_file_location("loads", Path(__file__).with_name("urm-feed-load-audit.py"))
loads = module_from_spec(spec)
spec.loader.exec_module(loads)
spec = spec_from_file_location("allocation", Path(__file__).with_name("urm-allocation-audit.py"))
allocation = module_from_spec(spec)
spec.loader.exec_module(allocation)
TAIL = bytes([1, 1, 0, 1])
producer, feed = loads.producer, loads.feed
head, snapshot = loads.head, loads.snapshot


def split(bits, stale, counts):
    src, tag, left, right = head(bits, stale), head(()), head(()), head(())
    levels = dict(seed=2, read=1, left=5, right=4, test=3, extend=2, done=0, bad=0)
    pc, steps, work = "seed", 0, 0
    bound = len(bits)+len(stale)

    def room():
        return sum(len(h.live)+len(h.free) for h in (src, tag, left, right))

    while levels[pc]:
        before = room()
        rank = 5*len(src.live)+levels[pc]
        if pc == "seed":
            tag.put(0)
            pc, fee = "read", 2
        elif pc == "read":
            x = src.get()
            pc, fee = ("bad", 1) if x is None else ("left", 3)
        elif pc == "left":
            left.put(1)
            pc, fee = "right", 2
        elif pc == "right":
            right.put(1)
            pc, fee = "test", 2
        elif pc == "test":
            pc, fee = ("extend" if x else "done"), 1
        else:
            assert pc == "extend"
            tag.put(1)
            pc, fee = "read", 2
        assert 5*len(src.live)+levels[pc] < rank and before <= room()
        steps += 1
        work += fee
    if 0 not in bits:
        assert pc == "bad" and not src.live
        assert (steps, work) == (5*len(bits)+2, 10*len(bits)+3)
        counts.update(rejected=1, failed_steps=steps, failed_work=work)
        return None
    b = bits.index(0)+1
    assert pc == "done" and (steps, work) == (5*b, 10*b)
    assert snapshot(src) == (tuple(bits[b:]), tuple(bits[:b][::-1])+tuple(stale))
    assert snapshot(tag) == (tuple(bits[:b]), ())
    assert snapshot(left) == snapshot(right) == ((1,)*b, ())
    assert room() == bound+3*b
    counts.update(splits=1, steps=steps, work=work, new_cells=3*b)
    return bytes(src.live), tag, list(left.live), list(right.live)


def synthetic():
    counts = Counter()
    for d in range(10):
        for bits in product((0, 1), repeat=d):
            for stale in ((), (0, 1, 1, 0, 1)):
                split(bits, stale, counts)
    for n in (31, 63, 127):
        split(producer.unary(n)+b"\0\1", (1, 1), counts)
        split((1,)*n, (0,), counts)
    assert counts["rejected"] == 23 and counts["splits"] == 2029
    print("Slot prefix synthetic", counts)


def inspect(tag, left, right, expected, totals):
    initial = snapshot(tag)
    fork = feed.fork
    out, _, cost, _ = fork.run("one", (initial, fork.BLANK, fork.BLANK, fork.BLANK),
                                fork.cells(initial)+3*len(tag.live), set())
    assert out[0] == initial
    test = Counter()
    clock, (a, u), l = feed.route(head(*out[1]), left, (), test)
    _, (c, v), r = feed.route(clock, right, (), test)
    assert test["restored"] == 2
    ok, _ = feed.emit.replay(a, c, u, v, test)
    assert ok == expected
    totals.update(inspections=1, pair_passed=ok, inspect_work=cost+l+r+test["work"])


def sweep(tree, tables, tag, left, right, totals):
    """A single pair of mutable slot lists crosses every table boundary."""
    rows = iter(tables)
    b, saved, slots = len(tag.live), snapshot(tag), (left, right)
    assert left is not right

    def visit(node):
        op, children = node
        subs = [visit(child) for child in children]
        if op[0] in ("add", "join"):
            expected = iter(product(*(reversed(xs) for xs in subs)))
            tails = (TAIL,)*len(subs)
            tapes = [producer.frames.write(b, xs)+tails[i] for i, xs in enumerate(subs)]
            initial = tapes.copy()

            def group(*keys):
                group_rows = next(expected)
                assert keys == tuple(map(producer.frames.reference, group_rows))
                sources = [head(key) for key in keys]
                for src in sources:
                    src.put(1)
                totals.update(marker_work=2*len(sources))
                if len(sources) == 2:
                    ok = all((r >= 0) == (s >= 0) and not (u and v)
                             for (r, u), (s, v) in zip(group_rows[0][0], group_rows[1][0],
                                                       strict=True))
                    inspect(tag, *(bytes(h.live) for h in sources), ok, totals)
                loads.deliver(b, tag, group_rows, sources, totals)

            def outer(key):
                if len(subs) == 1:
                    group(key)
                else:
                    tapes[1] = loads.round_trip(slots[1], tapes[1], subs[1], tails[1],
                                                lambda y: group(key, y), totals)

            tapes[0] = loads.round_trip(slots[0], tapes[0], subs[0], tails[0], outer, totals)
            assert next(expected, None) is None and initial == tapes
            assert left == right == [1]*b and snapshot(tag) == saved
            totals[op[0]] += 1
        return next(rows)

    visit(tree)
    assert next(rows, None) is None
    totals.update(trees=1, nodes=len(tables))


def supplied(splits, decoder):
    for edges, bags in loads.fixtures():
        q = max((x for bag in bags for x in bag), default=-1)+1
        tree = producer.link.radix.normalize(q, edges, bags, [None]+[0]*(len(bags)-1))
        b = max(1, max(len(node.bag) for node in tree))
        m, v, s = len(edges), max(1, q.bit_length()), max(1, len(edges).bit_length())+8
        names = allocation.named(tree, v, len(tree)-1)
        dense = bytes(q*(q+1)//2*(4+s))
        bits, tag, left, right = split(producer.unary(b-1)+names+dense, (0, 1), splits)
        assert bits == names+dense
        outline, data, count = allocation.translate(bits, v, b, len(tree))
        assert count["inputs"] == len(names) and count["nodes"] == len(tree)
        assert data == dense
        maps = producer.link.radix.fiber.schedule(tree, b)
        assert outline == producer.outline(tree, maps, v, len(tree)-1)
        parsed, _, _, rest = producer.read(bytes(outline)+data, q, b, v, s, len(tree))
        assert not rest
        decoder.update(count)
        decoder["dense"] += len(data)
        _, tables = producer.produce(parsed, b, v, s, m, Counter())
        yield bits, tag, left, right, parsed, tables


def replay():
    splits, decoder, totals = Counter(), Counter(), Counter()
    for _, tag, left, right, parsed, tables in supplied(splits, decoder):
        sweep(parsed, tables, tag, left, right, totals)
    assert totals["trees"] == splits["splits"] == 13 and totals["nodes"] == 129
    assert totals["trips"] == 69 and totals["groups"] == 355
    assert totals["inspections"] == 215 and totals["pair_passed"] == totals["compatible"] == 79
    work = splits["work"]+sum(totals[k] for k in ("work", "marker_work", "frame_work",
                                                   "dimensions", "inspect_work"))
    assert work == 18027756
    print("Slot prefix on producer input", splits)
    print("Named decoder, separate account", decoder)
    print("Clock reuse in postorder", totals)
    print("Setup plus table delivery", work)
    return work, totals


if __name__ == "__main__":
    synthetic()
    replay()
