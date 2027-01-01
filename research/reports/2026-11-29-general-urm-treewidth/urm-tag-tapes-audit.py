"""Replay the tag generator on seven heads. Only carries control the loops.

Check work and storage independently of the interpreter's older accounting.
The bank still reports its reference generation and tag-write charges.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations_with_replacement
from pathlib import Path
from unittest.mock import patch

spec = spec_from_file_location("clock", Path(__file__).with_name("urm-tag-clock-audit.py"))
clock = module_from_spec(spec)
spec.loader.exec_module(clock)
bank, header, Head = clock.bank, clock.header, clock.Head


def run(w, d):
    remaining, left, inner, right, scratch, tags = (Head() for _ in range(6))
    heads = w, remaining, left, inner, right, scratch, tags
    stats = Counter()
    held = peak = w.cells()

    def observe():
        nonlocal peak
        assert sum(h.cells() for h in heads) == held
        peak = max(peak, held)

    def pop(h):
        x = h.live.popleft()
        h.free.appendleft(x)
        h.moves += 1
        stats["reads"] += 1
        observe()
        return x

    def push(h, x):
        nonlocal held
        if h.free:
            stats["reuse"] += 1
        else:
            held += 1
        bank.streamed.push(h, x)
        stats["writes"] += 1
        observe()

    def turn(src, dst, twin=None):
        for _ in range(d):
            x = pop(src)
            push(dst, x)
            if twin is not None:
                push(twin, x)

    def clone(src, dst):
        turn(src, scratch)
        turn(scratch, src, dst)

    def emit(src):
        turn(src, scratch, tags)
        turn(scratch, src)

    def change(src, inc):
        c, y = inc, 1-inc
        stats["seeds"] += 1
        for _ in range(d):
            x = pop(src)
            p = x ^ y
            push(scratch, p ^ c)
            c = (x & y) | (p & c)
            stats["gates"] += 5
        turn(scratch, src)
        if inc:
            assert not c
        else:
            stats["tests"] += 1
        return c

    turn(w, right)
    turn(right, remaining)
    for _ in range(d):
        push(left, 0)
    while True:
        clone(remaining, inner)
        if not change(remaining, 0):
            break
        clone(left, right)
        while change(inner, 0):
            emit(left)
            emit(right)
            change(right, 1)
        for h in (inner, right):
            for _ in range(d):
                pop(h)
        change(left, 1)

    assert all(h.cells() == d for h in heads[1:-1])
    assert not right.live and not scratch.live and not tags.free
    assert all(remaining.live) and not any(inner.live)
    assert peak == held == w.cells()+5*d+tags.cells()
    moves = sum(h.moves for h in heads)
    assert moves == stats["reads"]+stats["writes"]
    stats["work"] = 2*moves+stats["gates"]+stats["tests"]+stats["seeds"]
    return tags, peak, stats, heads[:-1]


def checked(w, q, d, totals):
    live, stale = header.snapshot(w)
    assert len(live) == d and sum(x << i for i, x in enumerate(live)) == q
    tags, peak, stats, retired = run(w, d)
    assert header.snapshot(w) == ((), live[::-1]+stale)
    pairs = q*(q+1)//2
    # Reference order uses no calls to the adder or tag generator.
    reference = bytes((v >> j) & 1 for pair in combinations_with_replacement(range(q), 2)
                      for v in pair for j in range(d))
    assert bytes(tags.live) == reference[::-1] and tags.moves == 2*d*pairs
    assert stats["tests"] == pairs+2*q+1 and stats["seeds"] == 2*pairs+3*q+1
    assert stats["gates"] == 5*d*stats["seeds"]
    assert stats["writes"]-stats["reuse"] == 5*d+2*d*pairs
    assert stats["work"] == 33*d+2+q*(63*d+5)+pairs*(46*d+3)
    old = 3*d+2*tags.cells()+(31*d+10)*stats["seeds"]+stats["tests"]
    saved = old-stats["work"]
    assert saved == d+9+pairs*(20*d+18)+q*(30*d+27)
    totals.update(stats)
    totals.update(files=1, zero=not q, stale=bool(stale), pairs=pairs, saved=saved)
    totals["peak"] = max(totals["peak"], peak)
    return tags, pairs, retired


def words():
    totals = Counter()
    for d in range(1, 7):
        for q in range(1 << d):
            bits = tuple((q >> j) & 1 for j in range(d))
            for f in ((), (1, 0)*d):
                checked(Head(bits, f), q, d, totals)
    for q in (64, 65, 127, 128, 129):
        _, w = clock.converted(header.convert, header.tag(q), (), (1, 0)*q, (), Counter())
        checked(w, q, q.bit_length(), totals)
    assert totals["files"] == 257 and totals["zero"] == 12
    print("Words and boundaries", totals)


def exercise(label, replay, count, named=False):
    convert, pending, totals = header.convert, [], Counter()

    def capture(bits, *args):
        if bits.index(0)+1 == len(bits):
            return convert(bits, *args)
        result, head = clock.converted(convert, bits, *args)
        assert not pending
        pending.append(head)
        return result

    def supply(q, d):
        if named:
            head = pending.pop()
        elif d == max(1, q.bit_length()):
            _, head = clock.converted(convert, header.tag(q), (), (), (), Counter())
        else:
            assert q == 0
            head = Head((0,)*d)
        return checked(head, q, d, totals)

    recover, reverse, nodes = bank.streamed.recover, bank.reverse_bank, []

    def tally(head, stats):
        old = stats["count_peak"]
        stats["count_peak"] = 0
        n = recover(head, stats)
        assert not nodes
        nodes.append((n, stats["count_peak"]))
        stats["count_peak"] = max(old, stats["count_peak"])
        return n

    def admit(column, q, m, s, bits, stats, free=(), spare=()):
        d = column.v
        tags, pairs, retired = supply(q, d)
        old = stats["five_peak"]
        stats["five_peak"] = 0
        with patch.object(bank, "grouped_head", return_value=(tags, pairs)) as port:
            answer = reverse(column, q, m, s, bits, stats, free, spare)
        port.assert_called_once_with(q, d, stats)
        assert not tags.live and tags.cells() == pairs*2*d
        if nodes:
            assert not spare
            n, node = nodes.pop()
            ell = max(1, n.bit_length())
            total = node+sum(h.cells() for h in retired)+stats["five_peak"]
            assert total == (n+1+max(n//2+1, ell)+2*ell+retired[0].cells()+5*d+
                             2*d*pairs+2*len(bits)+len(free)+column.src.cells()*(1+bool(pairs)))
            totals["combined"] = max(totals["combined"], total)
            totals["observed"] += 1
        stats["five_peak"] = max(old, stats["five_peak"])
        return answer

    with patch.object(header, "convert", capture), patch.object(bank.streamed, "recover", tally), \
            patch.object(bank, "reverse_bank", admit):
        replay()
    assert not pending and not nodes and totals["files"] == count
    assert totals["observed"] == (count if named or replay is bank.normalized else 0)
    print(label, totals)


if __name__ == "__main__":
    words()
    exercise("Synthetic tapes", bank.synthetic, 642)
    exercise("Empty tapes", bank.unused_edges, 20)
    exercise("Normalized tapes", bank.normalized, 166)
    exercise("Fixture tapes", lambda: bank.replay(False), 13, named=True)
    exercise("Named tapes", lambda: bank.replay(True), 9, named=True)
