"""Keep the insertion stack intact until its parent requests a row.

The list model supplies expected answers and traces only. Reuse the earlier
operand layout, insertion routine, right replay and root query comparison.
"""
from collections import Counter
from contextlib import redirect_stdout
from importlib.util import module_from_spec, spec_from_file_location
from io import StringIO
from itertools import product
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


index, attach = load("index-tape"), load("attach")
job = index.job


def rows(tape, codec, stats):
    """Both stacks pop at the right. A hit can leave the next marker unread."""
    w = codec.width
    while tape.pop():
        tmp, plain = bytearray(), bytearray()
        reads, writes, tests = 1, 0, 1
        while tape.pop():
            tmp.append(tape.pop())
            reads += 2
            writes += 1
            tests += 1
        reads += 1
        tests += 1
        while tmp:
            plain.append(tmp.pop())
            reads += 1
            writes += 1
            tests += 1
        tests += 1
        lanes = bytes(tape.pop() for _ in range(w))
        u = len(plain)
        price = 12*u+7+2*w
        index.charge(stats, reads+w, writes, tests, price)
        assert 2*w <= price <= 6*(2*u+2+w)
        stats.update(rows=1, table_ports=2*w)
        yield bytes(reversed(plain)), None, codec.decode(lanes)
    index.charge(stats, 1, 0, 1, 3)
    stats["stops"] += 1


def stage(tape, codec, stats):
    held, ready, meter = bytearray(), bytearray(), Counter()
    size = len(tape)
    for _, _, ref in rows(tape, codec, stats):
        held.append(1)
        held.extend(codec.encode(ref))
        meter.update(tests=1, writes=1+codec.width, count=1)
        assert len(held)+len(tape) <= size
    meter["tests"] += 1
    attach.turn(held, ready, meter)
    charge = 2*(meter["reads"]+meter["writes"])+meter["tests"]
    assert charge == 7*len(ready)+meter["count"]+2
    assert len(ready) == (1+codec.width)*meter["count"] <= size-len(tape)-1
    stats.update(staged=meter["count"], stage_work=charge)
    return ready


def restore(saved, codec, stats):
    """The waiting block ends each word with one. Each new stack word starts with one."""
    left = bytearray()
    w, start = codec.width, saved.head
    while True:
        saved.stats["marker tests"] += 1
        if not saved.pop():
            break
        scratch = bytearray(saved.pop() for _ in range(w))
        lanes = bytes(scratch.pop() for _ in range(w))
        left.extend(reversed(codec.encode(codec.decode(lanes))))
        left.append(1)
    assert len(left)+1 == start-saved.head
    count = len(left)//(w+1)
    extra = 4*w*count+2*len(left)+3*count
    assert extra <= 4*(2*(start-saved.head)+count+1)
    stats.update(left=count, restore_extra=extra)
    while left:
        assert left.pop() == 1
        stats["left_ports"] += 2*w
        yield codec.decode(bytes(left.pop() for _ in range(w)))


def synthetic():
    keys = [bytes(xs) for n in range(3) for xs in product(range(2), repeat=n)]
    stats, query = Counter(), Counter()
    for width in (0, 1, 2, 9):
        codec = SimpleNamespace(width=width, encode=bytes, decode=bytes)
        for count in range(4):
            for ks in product(keys, repeat=count):
                refs = [bytes(i >> (j % 2) & 1 for j in range(width)) for i in range(count)]
                pairs = list(zip(ks, refs, strict=True))
                suffix = index.encode(pairs[::-1])+b"\1\0\1"
                bits = index.encode(pairs)
                old = bytearray(reversed(bits+suffix))
                oracle = index.drain(old, codec, Counter())
                for key in keys:
                    tape = bytearray(reversed(bits+suffix))
                    i, x = index.lookup(key, rows(tape, codec, stats), None, query)
                    hit = key in ks
                    assert i == (ks.index(key) if hit else count)
                    assert x == (oracle[i][2] if hit else None)
                    assert bytes(reversed(tape)) == (index.encode(pairs[i+1:]) if hit else b"")+suffix
                    stats.update(early=hit and i+1 < count, repeated=ks.count(key) > 1)
                saved = job.operand.OperandTape(b"\1\0", b"\1\0\1\1\1")
                for order in (bits, index.encode(pairs[::-1])):
                    tape = bytearray(reversed(order+suffix))
                    saved.put(x for _, _, x in rows(tape, codec, stats))
                    assert tape == old
                peak = 2*(1+count*(1+width))
                assert saved.peak == peak and saved.cells[:2] == b"\1\0"
                assert list(restore(saved, codec, stats)) == refs[::-1]
                tape = bytearray(reversed(bits+suffix))
                right = stage(tape, codec, stats)
                assert tape == old
                for x, ref in zip(restore(saved, codec, stats), refs, strict=True):
                    assert x == ref
                    assert [y for y, _ in attach.scan(right, ks, codec, Counter())] == refs
                saved.check(2, 2*count, width)
                stats["cases"] += 1
    assert stats["cases"] == 1600 and query["queries"] == 11200
    print("Nested transfers", stats["cases"], "root probes", query["queries"],
          "early hits", stats["early"], "repeated hits", stats["repeated"])


def assemble(api, writer, b, parsed, stats):
    codec = job.operand.Waiting(api, writer)
    saved = codec.tape
    trace, meter = [], Counter()
    before = stats.copy()

    def groups(children, items):
        if not children:
            yield (), items
            return
        first = visit(children[0])
        if len(children) == 1:
            for (_, _, x), g in zip(rows(first, codec, stats), items, strict=True):
                stats["unary"] += 1
                yield (x,), g
            assert not first
            return
        saved.put(codec.encode(x) for _, _, x in rows(first, codec, stats))
        assert not first
        second = visit(children[1])
        right = stage(second, codec, stats)
        assert not second
        stats["joins"] += 1
        for x, g in zip(restore(saved, codec, stats), items, strict=True):
            assert len(g)*(1+codec.width) == len(right)
            for y, seeds in attach.scan(right, g, codec, meter):
                stats.update(right_ports=2*codec.width, matches=1)
                yield (x, y), seeds

    def write(op, x, y):
        trace.append((op, x, y))
        return writer.write(op, x, y)

    def visit(node):
        children, raw, items = node
        jobs = []
        for refs, seeds in groups(children, items):
            if refs:
                writer.stats["child groups"] += 1
                writer.stats["empty child groups"] += not seeds
            jobs.extend((refs, take, x) for take, x in seeds)
        assert len(raw) == len(jobs)
        tape = bytearray([0])
        for key, (refs, take, x) in zip(reversed(raw), reversed(jobs), strict=True):
            if x.edge is not None and not take:
                x = write("skip", x, x)
            for child in reversed(refs):
                x = write("mul", child, x)
            trace.append(("scan", key))
            probes, gates, _, _ = index.insert(tape, key, x, codec,
                                                lambda a, c: write("alt", a, c), meter)
            writer.stats["probes"] += probes
            writer.stats["key gates"] += gates
        stats.update(nodes=1, entries=len(tape)-1)
        return tape

    root = visit(parsed)
    saved.check(stats["joins"]-before["joins"], stats["left"]-before["left"], codec.width)
    key = api.keys.tag(((api.radix.slots.OFF,)*b, ()))
    trace.append(("scan", key))
    probe = Counter()
    _, x = index.lookup(key, rows(root, codec, stats), writer.off, probe)
    writer.stats["probes"] += probe["probes"]
    writer.stats["key gates"] += probe["comparisons"]
    writer.pin(x)
    return trace


def replay():
    run, previous = job.trial.replay, job.assemble
    results = {}

    def order(lex):
        stats = Counter()

        def visit(api, writer, b, parsed, jobs):
            expected = job.trace(writer, lambda: previous(api, writer, b, parsed, jobs))
            other = api.Writer(writer.edges, writer.s, writer.v, writer.h, Counter())
            assert assemble(api, other, b, parsed, stats) == expected
            assert other.tape == writer.tape and other.events == writer.events
            assert other.clock == writer.clock and other.stats == writer.stats
            assert other.circuit.count == writer.circuit.count
            stats.update(trees=1, program=len(writer.tape))

        with patch.object(job, "assemble", visit):
            old = run(lex)
        assert (stats["trees"], stats["nodes"], stats["program"]) == (13, 129, 2535957)
        assert (stats["unary"], stats["left"], stats["staged"], stats["matches"]) == (1928, 21, 21, 215)
        assert stats["table_ports"] <= stats["work"] <= 6*stats["entries"]+3*stats["nodes"]
        results["Array" if lex else "Gap"] = stats
        return old

    with patch.object(job.trial, "replay", order), redirect_stdout(StringIO()):
        job.replay()
    assert results["Array"] == results["Gap"]
    print("Transfers per order", results["Array"])


if __name__ == "__main__":
    synthetic()
    replay()
