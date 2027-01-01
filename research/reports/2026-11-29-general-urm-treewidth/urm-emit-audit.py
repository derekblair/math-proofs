"""Replay generated compatibility circuits and check every action against its bounds."""
import re
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


def writer_table():
    """Read the finite write transitions themselves, then decode independently."""
    src = Path(__file__).with_name("URMEmitMachine.lean").read_text()
    ops = re.findall(r"\| \.w(\d+) => write s (true|false) \.(\w+)", src)
    assert len(ops) == 12
    result = {}
    for label, value, target in ops:
        i = int(label)
        assert target == (f"w{i-1}" if i > 1 else "build")
        result[i] = int(value == "true")
    return result


WRITE = writer_table()
ROW = "00" + "01" + "10" + "110" + "111"


def replay(left, right, used, other, stats):
    b = len(left)
    assert b == len(right) == len(used) == len(other)
    timer, tape = [1]*b, []
    masks = [list(reversed(xs)) for xs in (left, right, used, other)]
    released = [[] for _ in range(6)]
    heads = [timer, tape, *masks]
    actions = work = gates = 0
    rank = 61*b+2
    size = 5*b

    def step(price, level, pending=0):
        nonlocal actions, work, rank
        down = 61*len(timer)+4*len(tape)+5*pending+level
        assert down < rank
        rank = down
        assert size+12*len(timer)+pending <= 17*b
        actions += 1
        work += price

    def pop(i):
        x = heads[i].pop()
        released[i].append(x)
        return x

    while timer:
        pop(0)
        step(3, 2, 12)
        for n in range(12, 0, -1):
            tape.append(WRITE[n])
            size += 1
            step(2, 2, n-1)
    step(1, 1)
    assert size == 17*b
    assert "".join(map(str, reversed(tape))) == ROW*b
    assert (actions, work) == (13*b+1, 27*b+1)

    ok = 1
    while tape:
        a = pop(1)
        step(3, 1)
        c = pop(1)
        if a == 0:
            step(3, 4)
            x = pop(2+2*c)
            step(3, 3)
            y = pop(3+2*c)
            step(3, 2)
            if c:
                both = x & y
            else:
                bad = x ^ y
        elif c == 0:
            step(3, 2)
            bad |= both
        else:
            step(3, 1)
            invert = pop(1) == 0
            step(3, 2)
            if invert:
                bad ^= 1
            else:
                ok &= bad
        gates += 1
        step(1, 1)
    step(1, 0)
    assert not any(heads) and sum(map(len, released)) == size
    assert (rank, actions, work, gates) == (0, 34*b+2, 80*b+2, 5*b)
    assert ok == (left == right and not any(x and y for x, y in zip(used, other)))
    stats.update(circuits=1, accepted=ok, actions=actions, gates=gates, work=work, writes=12*b)
    return ok, gates


def complete_screens():
    """Use one generated answer per ordered pair of decoded child rows."""
    spec = spec_from_file_location("codes", Path(__file__).with_name("urm-code-audit.py"))
    codes = module_from_spec(spec)
    spec.loader.exec_module(codes)
    old = codes.compatible
    stats = Counter()
    previous = None

    def cached(g, left, right):
        nonlocal previous
        if previous is None or previous[0] is not left or previous[1] is not right:
            ok, price = replay(left.active, right.active, left.covered, right.covered, stats)
            check = codes.score.Signed()
            assert ok == old(check, left, right) and check.count == price
            previous = left, right, ok, price
        stats["calls"] += 1
        g.count += previous[3]
        return previous[2]

    with patch.object(codes, "compatible", cached):
        codes.check_raw_children()
    assert stats["circuits"] == 4096 and stats["calls"] == 12288
    print("Cached compatibility in framed and single-proposal filters", stats)


if __name__ == "__main__":
    totals = Counter()
    for b in range(5):
        for bits in product((0, 1), repeat=4*b):
            replay(*(bits[i*b:(i+1)*b] for i in range(4)), totals)
    assert totals["accepted"] == sum(6**i for i in range(5))
    print("All ordered masks through four slots", totals)
    complete_screens()
