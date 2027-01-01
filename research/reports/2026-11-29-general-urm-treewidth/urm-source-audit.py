"""Replay marker-derived tags and vertex words, then use the resulting heads.

Use the earlier elementary fork and turn interpreter. The quotient passes
read one bit at a time. The separate halving replay checks dirty heads.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch

spec = spec_from_file_location("setup", Path(__file__).with_name("urm-setup-audit.py"))
setup = module_from_spec(spec)
spec.loader.exec_module(setup)
fork, slot = setup.fork, setup.direct.slot


def transfer(s, d):
    n = len(s[0])
    cap = fork.cells(s)+len(d[0])+max(len(d[1]), n)
    out, steps, work, gates = fork.run("copy", (fork.BLANK, d, fork.BLANK, s),
                                       cap, set(), turn=True)
    assert (steps, work, gates) == (2*n+1, 5*n+1, 0)
    assert out[3] == ((), s[0][::-1]+s[1])
    assert out[1] == (s[0][::-1]+d[0], d[1][n:])
    return out[1], work, cap


def add_tag(source, dest):
    head, work, cells = transfer(source, fork.push(0, dest))
    n = len(source[0])
    assert head == ((1,)*n+(0,)+dest[0], dest[1][n+1:])
    assert cells == fork.cells(source)+len(dest[0])+max(len(dest[1]), n+1)
    return head, work+2, cells


def squeeze(fuel, word, stats):
    fuel, word = deque(fuel), deque(word)
    saved = deque()
    work, pushes = 1, 0
    if not word[0]:
        saved.appendleft(0)
        pushes += 1
        work += 2
    while fuel and word[0]:
        assert fuel.popleft() == 1
        low, quotient = 0, deque([0])
        work += 10
        pushes += 2  # quotient stop and parity bit
        while True:
            work += 3
            if not word.popleft():
                break
            low ^= 1
            if not low:
                quotient.appendleft(1)
                pushes += 1
                work += 2
        assert not word
        saved.appendleft(low)
        word = quotient
        stats["passes"] += 1
    assert tuple(word) == (0,)
    while fuel:
        assert fuel.popleft() == 1
        stats["discarded"] += 1
        work += 3
    return tuple(saved), work+4, pushes


def count(q, stats):
    s = ((1,)*q, ())
    out, steps, work, gates = fork.run("one", (s, fork.BLANK, fork.BLANK, fork.BLANK),
                                       4*q, set())
    assert (steps, work, gates) == (8*q+3, 18*q+3, 0)
    tag, tag_fee, cap = add_tag(out[0], fork.BLANK)
    stack, paid, pushes = squeeze(out[1][0], tag[0], stats)
    word, rev_fee, rev_cap = transfer((stack, ()), fork.BLANK)
    width = max(1, q.bit_length())
    assert word == (tuple(map(int, reversed(bin(q)[2:]))), ())
    assert len(stack) == width and pushes <= 3*q+1
    # Separate arithmetic formula for all pass charges.
    expected = 4+3*(q-q.bit_length())+(1 if q else 3)
    for j in range(q.bit_length()):
        expected += 3*((q >> j)+1)+2*(q >> (j+1))+10
    assert paid == expected <= 23*q+7
    fee = work+tag_fee+paid+rev_fee
    space = 4*q+cap+pushes+rev_cap
    assert fee == 18*q+3+5*q+3+expected+5*width+1
    assert fee+3 <= 64*(q+1) and space <= 11*q+4
    stats.update(words=1, vertex_marks=q, bits=width, pushes=pushes, word_work=fee)
    return word, fee, space


def synthetic():
    stats, splits = Counter(), Counter()
    for t, xs, f in product(range(9), fork.words(4), fork.words(5)):
        h, fee, cap = add_tag(((1,)*t, ()), (xs, f))
        assert fee == 5*t+3 and cap <= len(xs)+len(f)+2*t+1
        rest, tag, left, right = slot.split(*h, splits)
        assert rest == bytes(xs) and left == right == [1]*(t+1)
        assert tuple(tag.live) == (1,)*t+(0,)
        stats.update(cases=1, dirty=bool(f), overwritten=min(t+1, len(f)), work=fee)
    assert stats["cases"] == splits["splits"] == 17577
    print("Prefix generation", stats, "then split", splits)

    stats = Counter()
    tests = set(range(258)) | {(1 << j)+d for j in range(9, 12) for d in (-1, 0, 1)}
    for q in sorted(tests):
        count(q, stats)
    assert stats["words"] == 267
    print("Marker counts through 2049", stats)


def replay(sessions):
    # The old fixture builder supplies a reference prefix. Extract
    # its marker count, and pass only the generated head to split.
    split = slot.split
    pending, stats = [], Counter()

    def tagged(bits, stale, totals):
        t = bits.index(0)
        xs = tuple(bits[t+1:])
        h, work, cap = add_tag(((1,)*t, ()), (xs, tuple(stale)))
        assert bytes(h[0]) == bits and not pending
        pending.append((len(xs)+len(stale), t, work, cap))
        stats.update(tag_work=work, overwritten=min(t+1, len(stale)))
        return split(*h, totals)

    def endpoint(q, totals):
        size, t, work, cap = pending.pop()
        word, fee, space = count(q, stats)
        assert work+fee <= 64*(t+q+1)
        assert cap+space <= size+2*t+11*q+5
        stats.update(added=work+fee)
        stats["peak"] = max(stats["peak"], cap+space)
        width = len(word[0])
        start = (word, fork.BLANK, fork.BLANK, fork.BLANK)
        out, steps, paid, gates = fork.run("one", start, 4*width, set())
        assert out[0] == word and gates == 0 and out[1][0] == (1,)*width
        totals.update(vertices=q, width=width, clock_steps=steps, clock_work=paid)
        return out[1][0], paid, sum(map(fork.cells, out))

    with patch.object(slot, "split", tagged), patch.object(setup, "endpoint", endpoint):
        setup.replay(sessions)
    assert not pending and stats["words"] == (9 if sessions else 13)
    print("Session sources" if sessions else "Producer sources", stats)


if __name__ == "__main__":
    synthetic()
    replay(False)
    replay(True)
