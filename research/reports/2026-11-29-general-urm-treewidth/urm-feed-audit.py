"""Route marked child records in situ, including complete table suffixes."""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


producer, fork, needle, emit = map(load, ("producer", "fork-step", "needle", "emit"))
Head = needle.raw.Head


def snapshot(head):
    return tuple(head.live), tuple(reversed(head.free))


def rewind(saved, source):
    d, s = snapshot(source), snapshot(saved)
    cap = fork.cells(s)+max(fork.cells(d), len(d[0])+len(s[0]))
    out, _, work, _ = fork.run("copy", (fork.BLANK, d, fork.BLANK, s), cap, set(), turn=True)
    source.live = deque(out[1][0])
    source.free = list(reversed(out[1][1]))
    return work


def route(timer, bits, stale, stats):
    source, tags, saved = Head(deque(bits)), Head(), Head()
    source.free = list(stale)
    fee, fields, b = 0, [], len(timer.live)
    for _ in range(2):
        pc = "read"
        while pc != "done":
            if pc == "read":
                x = source.get()
                assert x is not None
                pc, fee = "save", fee+3
            elif pc == "save":
                tags.put(x)
                pc, fee = "test", fee+2
            else:
                assert pc == "test"
                pc, fee = ("read" if x else "done"), fee+1
    length = len(tags.live)
    assert fee == 6*length and 3 <= length <= 6*b+3
    for _ in range(2):
        heads = [timer, source, saved, Head(), Head(), Head()]
        pc = needle.CLOCK
        while pc != needle.STOP:
            pc, cost = needle.step(pc, heads)
            fee += cost
        timer = heads[3]
        fields.append(tuple(heads[5].live))
    fee += rewind(saved, source)
    fee += rewind(tags, source)
    assert snapshot(source) == (tuple(bits), tuple(reversed(stale)))
    assert fee == 44*b+6+11*length
    stats.update(restored=1, header_bits=length)
    return timer, fields, fee


def pair(b, x, y, expected, stats):
    width = (tuple(producer.unary(b-1)), (1, 0))
    out, _, fee, _ = fork.run("one", (width, fork.BLANK, fork.BLANK, fork.BLANK),
                               fork.cells(width)+3*b, set())
    assert out[0] == width and out[1] == ((1,)*b, ())
    timer, (a, u), left = route(Head(deque(out[1][0])), x, (0, 1), stats)
    timer, (c, v), right = route(timer, y, (1, 0, 0), stats)
    assert snapshot(timer) == ((1,)*b, ())
    test = Counter()
    ok, _ = emit.replay(a, c, u, v, test)
    assert ok == expected
    paid = fee+left+right+test["work"]
    assert paid <= 318*b+83 <= 5*(80*b+2)
    stats.update(pairs=1, passed=ok, rejected=1-ok, work=paid)
    return ok


def replay(tree, b, tables, stats):
    rows = iter(tables)

    def visit(node):
        op, children = node
        subs = [visit(child) for child in children]
        if op[0] == "join":
            left, right = subs
            for i, j in product(range(len(left)), range(len(right))):
                x = producer.frames.write(b, left[i:]) + bytes([1, 0, 0])
                y = producer.frames.write(b, right[j:]) + bytes([1, 1, 0])
                ok = all((r >= 0) == (s >= 0) and not (u and v)
                         for (r, u), (s, v) in zip(left[i][0], right[j][0], strict=True))
                pair(b, x, y, ok, stats)
            stats["joins"] += 1
        return next(rows)

    visit(tree)
    assert next(rows, None) is None
    stats.update(nodes=len(tables))


if __name__ == "__main__":
    original, totals = producer.produce, Counter()

    def audited(tree, b, *args):
        tape, tables = original(tree, b, *args)
        replay(tree, b, tables, totals)
        return tape, tables

    with patch.object(producer, "produce", audited):
        producer.main()
    assert totals["nodes"] == 129 and totals["passed"] and totals["rejected"]
    print("Compatibility at marked child rows", totals)
