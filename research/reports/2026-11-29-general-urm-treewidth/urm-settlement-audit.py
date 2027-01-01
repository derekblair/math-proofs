"""Replay the waiting passes and all five writer transfers at every close.

The spool audit supplies nested emissions and the producer supplies packed
rows. Compare the observed stacks with the script and piles at each fixture.
These are interface samples, not a bound on all temporary storage.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


peak, spool = map(load, ("peak", "spool"))
frames = spool.producer.frames


def turn(clock, src, suffix, stats):
    """Count source and destination, both slot copies and the copy interface."""
    b = len(clock)
    dst, pos, high = b"\0"+suffix, 0, 0
    live = len(src)+len(dst)
    while src[pos]:
        assert len(src)-pos+len(dst) == live
        (_, _, _, end), key = peak.frame.reader(clock, src, pos+1, Counter(), "moves")
        assert clock == [1]*b and key == src[pos+1:end]
        high = max(high, live+2*b+peak.interfaces(key))
        dst = b"\1"+key+dst
        pos = end
        stats["keys"] += 1
    assert len(src)-pos+len(dst) == live
    stats.update(passes=1, empty=not pos)
    return dst, src[pos+1:], max(high, b+live)


def heads(bank, stats):
    """Replay the five transfers on occupied heads with distinct dirty tails."""
    live = [t.cells.copy() for t in bank]+[bytearray()]
    free = [bytearray((j+i) % 2 for j in range((i+stats["closes"]) % 8)) for i in range(7)]
    lengths = [len(x) for x in free]
    spent = tests = reuse = 0
    peak_size = 0

    def sample():
        nonlocal peak_size
        peak_size = max(peak_size, sum(len(a)+len(b) for a, b in zip(live, free, strict=True)))

    def pop(i):
        nonlocal spent
        x = live[i].pop()
        free[i].append(x)
        spent += 2
        return x

    def put(i, x):
        nonlocal spent, reuse
        if free[i]:
            free[i].pop()
            reuse += 1
        live[i].append(x)
        spent += 2

    def transfer(i, j, mode):
        nonlocal spent, tests
        if mode != "marked":
            put(j, 0)
        if mode == "unary":
            put(j, 1)
        sample()
        while True:
            spent += 1
            tests += 1
            if not pop(i):
                break
            put(j, 1 if mode == "unary" else pop(i))
            if mode != "plain":
                put(j, 1)
            sample()
        assert not live[i]
        sample()
        return len(live[j])

    # All five idle heads remain in each sample. Reuse the actual
    # key and action destinations as sources, then the same archive.
    total = sum(map(len, live))
    for i, j, mode in ((2, 3, "unary"), (4, 5, "unary"), (3, 0, "marked"),
                       (5, 0, "marked"), (1, 6, "plain")):
        total += transfer(i, j, mode)
    assert peak_size <= total+sum(lengths)
    stats.update(legs=5, tests=tests, reused=reuse, transfer_work=spent)
    return live[0], live[6], total, spent


def replay(tree, b, tapes, tail, stats):
    """Visit children in order. The left stack remains under the right call."""
    rows, clock = iter(tapes), [1]*b
    k = frames.keys.key_limit(b)
    copy = k*k+14*k
    resident = 1+(4*b+2)**(15*b+2)*(k+1)
    frame = resident+1+2*b+copy
    load_limit = 7*(k+1)+2*b+4*(7*b+1).bit_length()
    active = 2*b+2*(frame+load_limit)+1
    meter, piles, settled = Counter(), [], 0

    def fresh():
        tape = spool.Stack(meter)
        tape.push(0)
        return tape

    archive = fresh()

    def invariant():
        assert 2*len(archive.cells) <= sum(meter.values())
        assert 2*settled <= 11*len(archive.cells)

    def close(groups, depth):
        nonlocal settled
        pile, count, raw, items, acts = (fresh() for _ in range(5))

        def emit(group, level):
            for item in reversed(group):
                if level:
                    items.push(0)
                    emit(item, level-1)
                    items.header(acts)
                    stats["empty_groups"] += not item
                else:
                    key, seed = item
                    pile.tag(1)
                    for field, body in ((key, raw), (seed, acts)):
                        tmp = fresh()
                        for bit in field:
                            if body is raw:
                                pile.tag(bit)
                            tmp.tag(bit)
                        tmp.pump(body.tag)
                    count.push(1)
                    stats["emissions"] += 1
                items.push(1)

        emit(groups, depth)
        a, p, n, l, u, h = (len(z.cells) for z in (archive, pile, count, raw, items, acts))
        actual = heads((archive, pile, count, raw, items, acts), stats)
        start = sum(meter.values())
        count.header(raw)
        items.header(acts)
        assert not count.cells and not items.cells
        sealed = len(raw.cells)+len(acts.cells)
        raw.pump(archive.tag)
        first = len(archive.cells)
        acts.pump(archive.tag)
        last = len(archive.cells)
        plain = fresh()
        pile.pump(plain.push)
        piles.append(plain.cells[::-1])
        here = a+p+n+l+u+h+sealed+first+last+len(plain.cells)
        assert actual == (archive.cells, plain.cells, here, sum(meter.values())-start)
        # Independent count from the unsealed body sizes and the two tags.
        key_bits, seed_bits = (l-1)//2, (h-1)//2
        assert here == 3*a+11*key_bits+10*(n-1)+5*(u-1)+6*seed_bits+18
        assert here <= 3*a+11*((last-a)//2)
        settled = max(settled, here)
        invariant()
        stats["closes"] += 1

    def visit(node, stack):
        children, groups = node
        archive.tag(bool(children))
        archive.tag(len(children) == 2)
        invariant()
        depth, high, moves = 0, len(stack), 0
        if children:
            left, depth, high, moves = visit(children[0], stack)
            if len(children) == 2:
                saved, rest, out = turn(clock, left, stack, stats)
                assert not rest and len(saved) == len(stack)+len(left)
                right, d, h, m = visit(children[1], saved)
                recovered, rest, back = turn(clock, saved, b"", stats)
                assert recovered == left and rest == stack
                # Recovery retains the complete right result. The spare
                # clock is live for both turns, including at a bare stop.
                here = b+max(out, len(right)+back)
                tight = len(stack)+b+len(left)+1+2*b+copy+len(right)
                assert here <= tight <= len(stack)+active
                depth, high, moves = max(depth, d+1), max(high, h), max(moves, m, here)
        assert len(stack) <= high <= len(stack)+depth*resident
        assert moves <= high+active
        close(groups, len(children))
        tape = next(rows)
        assert len(tape) <= resident
        return tape, depth, high, moves

    invariant()
    _, depth, high, moves = visit(tree, tail)
    assert next(rows, None) is None
    output = spool.Stack(meter)
    before = sum(meter.values())
    archive.pump(output.push)
    script = output.cells[::-1]
    work = sum(meter.values())
    assert settled <= work == before+7*len(script)+3
    stats.update(trees=1, writer=work, script=len(script))
    for name, value in (("max_depth", depth), ("max_waiting", high),
                        ("max_moves", moves), ("max_settlement", settled)):
        stats[name] = max(stats[name], value)
    return script, piles, meter


def synthetic():
    stats = Counter()
    key = frames.tagged(0, 0, bytes(6))
    small = [b"\0", b"\1"+key+b"\0", b"\1"+key+b"\1"+key[:-1]+b"\1\0"]
    leaf = ([], [])
    for i, j, r in product(small, repeat=3):
        # Writer and table data are independent in these synthetic cases.
        groups = [[], [[], [(key, b"\1"), (key, b"")]], [[]]]
        tree = ([leaf, ([leaf, leaf], groups)], groups)
        expected = spool.spool(tree, b"")
        for n in range(5):
            for bits in product(range(2), repeat=n):
                assert replay(tree, 1, [i, j, r, r, i], bytes(bits), stats) == expected
    assert stats["trees"] == 837 and stats["max_depth"] == 2 and stats["empty"]
    assert stats["legs"] == 5*stats["closes"] and stats["reused"]
    print("Synthetic double joins", stats)


def main():
    stats, pending = Counter(), []
    produce, compare = spool.producer.produce, spool.compare

    def capture(tree, b, *args):
        result = produce(tree, b, *args)
        assert not pending
        pending.append((b, [bytes(frames.write(b, xs)) for xs in result[1]]))
        return result

    def check(tree, tail, totals, expected):
        b, tapes = pending.pop()
        script, piles, _ = replay(tree, b, tapes, b"", stats)
        assert (script, piles) == expected
        compare(tree, tail, totals, expected)

    with patch.object(spool.producer, "produce", capture), patch.object(spool, "compare", check):
        totals = spool.replay(True)
    assert not pending
    assert stats["trees"] == 13 and stats["closes"] == 129
    assert stats["passes"] == 8 and stats["keys"] == 42 and stats["max_waiting"] == 439
    assert stats["emissions"] == 2042 and stats["script"] == 152043
    assert stats["writer"] == totals["work"] == 5287671
    assert stats["legs"] == 5*stats["closes"] and stats["reused"]
    print("Producer settlement and waiting", stats)


if __name__ == "__main__":
    synthetic()
    main()
