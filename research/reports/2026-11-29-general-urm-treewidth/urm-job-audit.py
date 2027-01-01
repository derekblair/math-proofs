"""Execute a node's zipped keys and jobs on two bit stacks.

The replay uses the trial producer and the existing operand layout.
It compares every insertion and instruction with the direct linker.
"""
from collections import Counter, deque
from contextlib import redirect_stdout
from importlib.util import module_from_spec, spec_from_file_location
from io import StringIO
from itertools import product
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch


spec = spec_from_file_location("operand", Path(__file__).with_name("urm-operand-audit.py"))
operand = module_from_spec(spec)
spec.loader.exec_module(operand)
stream, trial = operand.stream, operand.trial
PLACE, MUL, USE, SKIP = range(4)


def execute(pairs, codec, writer, stats, bottom=b"", free=b""):
    """Fixed-width operands and variable-length keys. A single zero ends the node."""
    keys = stream.HeaderTape(bottom, free)
    ops = stream.HeaderTape(bottom[::-1], free[::-1])
    width = codec.width
    tests = 0
    size = words = chars = 0

    def opcode(code):
        ops.push(code & 1)
        ops.push(code >> 1)
        ops.push(1)

    def send(code, ref):
        nonlocal tests
        tests += 2  # task constructor
        for bit in codec.encode(ref):
            ops.push(bit)
        opcode(code)

    ops.push(0)
    for key, refs, skip, ref in pairs:
        tests += 2  # zipped inputs
        keys.push(0)
        for bit in key:
            keys.push(bit)
            keys.push(1)
        opcode(PLACE)
        for child in refs:
            send(MUL, child)
        send(SKIP if skip else USE, ref)
        r = 1+len(refs)
        assert r <= 3
        stats[f"arity {r-1}"] += 1
        size += 1
        words += r
        chars += len(key)
    tests += 2

    def test(tape):
        nonlocal tests
        tests += 1
        return tape.pop()

    rows, current = [], None
    output = 0
    while test(ops):
        code = 2*test(ops)+test(ops)
        if code == PLACE:
            assert current is not None
            buf = deque()
            while test(keys):
                buf.appendleft(keys.pop())
                output += 1  # a write and a move on the plain key buffer
            key = bytes(buf)
            i = writer.scan(key, rows)
            if i == len(rows):
                rows.append((key, None, current))
            else:
                tag, label, old = rows[i]
                rows[i] = tag, label, writer.write("alt", current, old)
                stats["alt"] += 1
            current = None
            continue
        word = deque()
        for _ in range(width):
            word.appendleft(ops.pop())
        x = codec.decode(bytes(word))
        if code == MUL:
            assert current is not None
            current = writer.write("mul", x, current)
            stats["mul"] += 1
        else:
            assert current is None
            current = x if code == USE else writer.write("skip", x, x)
            stats["use" if code == USE else "skip"] += 1
    assert current is None and output == chars

    assert keys.peak == size+2*chars
    assert ops.peak == 1+3*(size+words)+width*words
    for tape, prefix, scratch in ((keys, bottom, free), (ops, bottom[::-1], free[::-1])):
        assert tape.head == tape.base and tape.cells[:tape.head] == prefix
        assert tape.cells[tape.head+tape.peak:] == scratch[tape.peak:]
        assert tape.stats == Counter(writes=tape.peak, reads=tape.peak,
                                     left=tape.peak, right=tape.peak)
    meter = keys.stats+ops.stats
    writes, reads = meter["writes"]+output, meter["reads"]
    moves = meter["left"]+meter["right"]+output
    work = writes+reads+moves+tests
    limit = 7+size*(73+12*width)+11*chars
    assert work == 7+22*size+11*chars+(17+4*width)*words <= limit
    stats.update(nodes=1, pairs=size, words=words, chars=chars, reads=reads, writes=writes,
                 moves=moves, tests=tests, work=work, limit=limit)
    stats["peak"] = max(stats["peak"], keys.peak+ops.peak)
    return rows


def synthetic():
    """Trace exact expression trees with distinguishable multiplier order."""
    writer = SimpleNamespace(write=lambda op, x, y: (op, x, y),
                             scan=lambda k, rows: next((i for i, z in enumerate(rows)
                                                         if z[0] == k), len(rows)))
    keys = [bytes(xs) for i in range(3) for xs in product(range(2), repeat=i)]
    cases = 0
    for width in range(3):
        words = [bytes(xs) for xs in product(range(2), repeat=width)]
        codec = SimpleNamespace(width=width, encode=bytes, decode=bytes)
        tasks = [(tuple(words[(i+1) % len(words)] for i in range(r)), skip, x)
                 for r, skip, x in product(range(3), range(2), words)]
        for i, key in enumerate(keys):
            pairs = [(key, *t) for t in tasks]
            # Empty nodes and pairs with identical or different keys.
            groups = [[], *([p] for p in pairs)]
            for p, q in product(pairs, repeat=2):
                groups.append([p, q])
                groups.append([p, (keys[i-1], *q[1:])])
            for group in groups:
                expected = {}
                for k, refs, skip, x in reversed(group):
                    y = ("skip", x, x) if skip else x
                    for ref in reversed(refs):
                        y = ("mul", ref, y)
                    expected[k] = ("alt", y, expected[k]) if k in expected else y
                rows = execute(iter(group), codec, writer, Counter(), key, b"\1\0"*12)
                assert rows == [(k, None, value) for k, value in expected.items()]
                cases += 1
    print("Independent job cases", cases)


def assemble(api, writer, b, parsed, stats):
    """Feed forward tasks from the separate parse. Saved rows also use a physical tape."""
    saved = operand.Waiting(api, writer)

    def visit(node):
        children, raw, groups = node
        sub = []
        if children:
            left = visit(children[0])
            if len(children) == 2:
                saved.append(left)
                right = visit(children[1])
                sub = [saved.pop(), right]
            else:
                sub = [left]

        def tasks():
            for refs, seeds in api.attach(sub, groups):
                if refs:
                    writer.stats["child groups"] += 1
                    writer.stats["empty child groups"] += not seeds
                for take, ref in seeds:
                    yield refs, ref.edge is not None and not take, ref

        pairs = ((k, *t) for k, t in zip(raw, tasks(), strict=True))
        return execute(pairs, saved, writer, stats)

    root = visit(parsed)
    saved.check(Counter())
    saved.tape.check(saved.stats["blocks"], saved.stats["rows"], saved.width)
    initial = (api.radix.slots.OFF,)*b, ()
    i = writer.scan(api.keys.tag(initial), root)
    writer.pin(root[i][2] if i < len(root) else writer.off)


def trace(writer, run):
    events = []
    scan, write = writer.scan, writer.write

    def place(key, rows):
        events.append(("scan", key))
        return scan(key, rows)

    def instruction(op, x, y):
        events.append((op, x, y))
        return write(op, x, y)

    with patch.object(writer, "scan", place), patch.object(writer, "write", instruction):
        run()
    return events


def replay():
    run, link = trial.replay, stream.link_from_bits
    results = {}

    def order(lex):
        stats = Counter()

        def check(api, writer, canonical, b, data, depth, suffix, totals, encode, fetch):
            expected = trace(writer, lambda: link(api, writer, canonical, b, data, depth,
                                                   suffix, totals, encode, fetch))
            tree, used, rest = api.parse(data, depth, b, writer.v, writer.s, writer.m)
            assert rest == suffix
            parsed = trial.producer.normalize_script(tree, b)
            actual = api.Writer(writer.edges, writer.s, writer.v, writer.h, Counter())
            assert trace(actual, lambda: assemble(api, actual, b, parsed, stats)) == expected
            assert actual.tape == writer.tape and actual.events == writer.events
            assert actual.clock == writer.clock and actual.stats == writer.stats
            assert actual.circuit.count == writer.circuit.count
            stats.update(trees=1, description=used, program=len(actual.tape))

        with patch.object(stream, "link_from_bits", check):
            old = run(lex)
        assert (stats["trees"], stats["nodes"], stats["pairs"]) == (13, 129, 2042)
        assert (stats["description"], stats["program"]) == (152043, 2535957)
        assert stats["skip"]+stats["mul"]+stats["alt"] == 3099
        results["Array" if lex else "Gap"] = stats
        return old

    with patch.object(trial, "replay", order), redirect_stdout(StringIO()):
        trial.main()
    assert results["Array"] == results["Gap"]
    for name, stats in results.items():
        print(name, "job stacks", stats)


if __name__ == "__main__":
    synthetic()
    replay()
