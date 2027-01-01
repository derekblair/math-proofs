"""Feed the job stacks directly from matched action groups and child operands.

Only the test oracle flattens the groups. At joins the right child supplies
one stream of fixed words. Each left row rewinds just the paired prefix.
"""
from collections import Counter
from contextlib import redirect_stdout
from importlib.util import module_from_spec, spec_from_file_location
from io import StringIO
from itertools import product
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch


spec = spec_from_file_location("job", Path(__file__).with_name("urm-job-audit.py"))
job = module_from_spec(spec)
spec.loader.exec_module(job)


def turn(source, target, meter):
    while source:
        target.append(source.pop())
        meter.update(reads=1, writes=1, tests=1)
    meter["tests"] += 1


def stage(rows, codec, meter):
    temp, tape = bytearray(), bytearray()
    for _, _, ref in rows:
        meter["tests"] += 1
        temp.append(1)
        temp.extend(codec.encode(ref))
        meter["writes"] += codec.width+1
    meter["tests"] += 1
    turn(temp, tape, meter)
    assert len(tape) == len(rows)*(codec.width+1)
    return tape


def scan(tape, groups, codec, meter):
    before = bytes(tape)
    held = bytearray()
    for seeds in groups:
        if not tape:
            break
        meter["tests"] += 2
        held.append(tape.pop())
        assert held[-1] == 1
        start = len(held)
        for _ in range(codec.width):
            held.append(tape.pop())
        meter.update(reads=codec.width+1, writes=codec.width+1, matches=1)
        yield codec.decode(held[start:]), seeds
    meter["tests"] += 2
    assert len(held)+len(tape) == len(before)
    meter["partial"] += 0 < len(held) < len(before)
    turn(held, tape, meter)
    assert tape == before and not held


def headers(groups, arity):
    """Use just the unary headers as a lower bound on the action field."""
    return len(groups)+1 + (sum(headers(g, arity-1) for g in groups) if arity else 0)


def price(children, groups, width):
    if not children:
        return 1+4*len(groups)
    outer = groups[:len(children[0])]
    if len(children) == 1:
        return 2+(3+2*width)*len(outer)+4*sum(map(len, outer))
    r = len(children[1])
    pairs = sum(min(r, len(g)) for g in outer)
    actions = sum(len(s) for g in outer for s in g[:r])
    return 4+(8+7*width)*r+(5+2*width)*len(outer)+(12+9*width)*pairs+4*actions


def deliver(raw, children, groups, codec, stats, writer_stats):
    keys = iter(raw)
    meter = Counter()
    width = codec.width
    arity = len(children)

    def send(refs, seeds):
        if refs:
            writer_stats["child groups"] += 1
            writer_stats["empty child groups"] += not seeds
        for take, ref in seeds:
            meter.update(tests=4, actions=1)
            key = next(keys, None)
            if key is not None:
                meter["delivered"] += 1
                yield key, refs, ref.edge is not None and not take, ref
        meter["tests"] += 1

    if not children:
        yield from send((), groups)
    else:
        if arity == 2:
            tape = stage(children[1], codec, meter)
            stats["peak"] = max(stats["peak"], len(tape))
            meter.update(joins=1, staged=len(children[1]))
        for (_, _, ref), group in zip(children[0], groups):
            word = codec.encode(ref)
            meter.update(tests=2, reads=len(word))
            left = codec.decode(word)
            if arity == 1:
                meter["unary"] += 1
                yield from send((left,), group)
            else:
                meter["left"] += 1
                for right, seeds in scan(tape, group, codec, meter):
                    yield from send((left, right), seeds)
        meter["tests"] += 2

    moves = meter["reads"]+meter["writes"]
    work = 2*moves+meter["tests"]
    tags = headers(groups, arity)
    extra = 2+(8+7*width)*len(children[1]) if arity == 2 else 0
    assert work == price(children, groups, width) <= (12+9*width)*tags+extra
    stats.update(meter)
    stats.update(moves=moves, work=work, headers=tags, nodes=1)


def synthetic():
    """Zip truncation at every level, with empty and partial right passes."""
    seeds = [(take, SimpleNamespace(edge=e)) for take, e in ((0, None), (0, 1), (1, 2))]
    chunks = [[], seeds[:1], seeds, seeds[1:]]
    stats = Counter()

    def check(children, groups):
        def flatten(rest, xs, refs):
            if not rest:
                return [(refs, x.edge is not None and not take, x) for take, x in xs]
            return [task for row, g in zip(rest[0], xs)
                    for task in flatten(rest[1:], g, refs+(row[2],))]

        tasks = flatten(children, groups, ())
        for size in {0, 1, len(tasks), len(tasks)+1}:
            keys = [bytes((i,)) for i in range(size)]
            pending = iter(keys)
            out = list(deliver(pending, children, groups, codec, stats, Counter()))
            assert out == [(k, *t) for k, t in zip(keys, tasks)]
            assert list(pending) == keys[len(tasks):]

    for width in (0, 1, 2, 8, 257):
        codec = SimpleNamespace(width=width, encode=bytes, decode=bytes)
        rows = [(b"", None, bytes((i >> (j % 2)) & 1 for j in range(width))) for i in range(3)]
        for g in chunks:
            check([], g)
        for l, n in product(range(4), repeat=2):
            check([rows[:l]], chunks[1:1+n])
            for r, offset in product(range(4), repeat=2):
                gs = [chunks[:(j+offset) % 4] for j in range(n)]
                check([rows[:l], rows[::-1][:r]], gs)
    assert (stats["nodes"], stats["partial"]) == (3175, 590)
    assert stats["actions"] > stats["delivered"]
    print("Independent attachment cases", stats["nodes"], "partial passes", stats["partial"])


def assemble(api, writer, b, parsed, jobs, stats):
    codec = job.operand.Waiting(api, writer)
    before = jobs["work"]
    local = Counter()

    def visit(node):
        children, raw, groups = node
        sub = []
        if children:
            left = visit(children[0])
            if len(children) == 2:
                codec.append(left)
                right = visit(children[1])
                sub = [codec.pop(), right]
            else:
                sub = [left]

        def checked():
            tasks = [(refs, ref.edge is not None and not take, ref)
                     for refs, seeds in api.attach(sub, groups) for take, ref in seeds]
            actual = deliver(raw, sub, groups, codec, local, writer.stats)
            for pair, key, task in zip(actual, raw, tasks, strict=True):
                assert pair == (key, *task)
                yield pair

        previous = jobs["work"]
        rows = job.execute(checked(), codec, writer, jobs)
        extent = sum(2*len(k)+2+codec.width for k, _, _ in rows)
        assert extent <= jobs["work"]-previous
        return rows

    root = visit(parsed)
    codec.check(Counter())
    codec.tape.check(codec.stats["blocks"], codec.stats["rows"], codec.width)
    initial = (api.radix.slots.OFF,)*b, ()
    i = writer.scan(api.keys.tag(initial), root)
    writer.pin(root[i][2] if i < len(root) else writer.off)
    charge = jobs["work"]-before
    bits = local["headers"]+2*local["nodes"]
    assert local["work"] <= (12+9*codec.width)*bits+8*charge
    stats["peak"] = max(stats["peak"], local.pop("peak", 0))
    stats.update(local)
    stats.update(trees=1, jobs=charge)


def replay():
    run = job.trial.replay
    results = {}

    def order(lex):
        stats = Counter()

        def visit(api, writer, b, parsed, jobs):
            assemble(api, writer, b, parsed, jobs, stats)

        with patch.object(job, "assemble", visit):
            old = run(lex)
        assert (stats["trees"], stats["nodes"], stats["delivered"]) == (13, 129, 2042)
        assert stats["headers"] == old["script groups"] == 6499
        assert stats["jobs"] == 12606929
        assert stats["joins"] == 4 and stats["left"] == 21 and stats["matches"] == 215
        assert stats["staged"] == 21 and stats["unary"] == 1928 and stats["peak"] == 9170
        assert stats["work"] == 4094136
        results["Array" if lex else "Gap"] = stats
        return old

    # Retain the original program, trace, clock and comparison checks.
    with patch.object(job.trial, "replay", order), redirect_stdout(StringIO()):
        job.replay()
    assert results["Array"] == results["Gap"]
    for name, stats in results.items():
        print(name, "attachment", stats)


if __name__ == "__main__":
    synthetic()
    replay()
