"""Read every selector row on reusable heads and retain the first hit.

Compare each pass with the raw latch. Then substitute physical selection
for every lookup in the raw program tests, including the assembled trees.
The pick cost includes the field work already reported by that interpreter.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("index", Path(__file__).with_name("urm-raw-index-audit.py"))
index = module_from_spec(spec)
spec.loader.exec_module(index)
raw, cells, turn = index.raw, index.cells, index.turn
reference = raw.select


def drain(head):
    work = 1
    while head.get() is not None:
        work += 3
    return work


def pick(src, timer, selectors, z, *, stale=False, suffix=()):
    assert not src.saved
    width, k = len(timer), len(selectors)
    oracle = raw.Tape(src.src)
    expected, clock = reference(oracle, timer.copy(), selectors.copy(), Counter())
    rows, dst = raw.Head(selectors), raw.Head(deque(suffix))
    active, source, saved = raw.Head(timer), raw.Head(src.src), raw.Head(src.saved)
    fresh, held, ordered, stack = (raw.Head() for _ in range(4))
    pack = active, source, saved, fresh, held, ordered, stack
    if stale:
        for i, head in enumerate((*pack, rows, dst)):
            head.free.extend([i % 2]*(i+1))
    initial, row_space = cells(*pack, dst), cells(rows)
    available = len(source.live)
    start = z["measured"]
    locked, work = False, 0
    while (flag := rows.get()) is not None:
        before, space = work, cells(*pack)
        work += 3+3
        field = z["field_work"]
        # Supply all six free sides, including the previous timer's
        # vacated cells. The live source and saved stacks stay in src.
        free = active.free, source.free, saved.free, fresh.free, held.free, ordered.free
        ordered.live, fresh.live = src.field(active.live, z, free=free)
        work += z["field_work"]-field
        if flag and not locked:
            work += turn(ordered, stack)
            locked = True
        else:
            work += drain(ordered)
            z["later_hits"] += flag
        active, fresh = fresh, active
        assert not (fresh.live or held.live or ordered.live)
        assert active.live == clock and len(stack.live) == locked*width
        assert work-before <= 22*width+9 and cells(*pack) <= space+5*width
        z["offers"] += 1
    work += 1
    work += turn(saved, source)
    work += turn(stack, dst)
    slots, kept = k*width, width*locked
    assert not (rows.live or saved.live or stack.live)
    assert cells(rows) == row_space and cells(*pack, dst) <= initial+7*slots
    assert src.src == oracle.src and active.live == clock
    assert locked == (expected is not None)
    assert tuple(dst.live) == (() if expected is None else tuple(expected))+suffix
    assert work == 25*slots+7*kept+9*k+3-9*max(0, slots-available)
    assert work <= k*(32*width+9)+3
    z.update(picks=1, hits=locked, hit_empty=locked and not width, pick_work=work,
             pick_fields=z["measured"]-start,
             pick_limit=k*(32*width+9)+3, padded=slots > available, excess=slots < available)
    return (dst.live if locked else None), active.live


def exhaustive():
    z = Counter()
    for k, d, n in product(range(4), range(4), range(7)):
        for word in product((0, 1), repeat=k+n):
            for suffix in ((), (1, 0)):
                flags, data = word[:k], word[k:]
                src, selectors = raw.Tape(data), deque(flags)
                answer, timer = pick(src, raw.marks(d), selectors, z, stale=True, suffix=suffix)
                assert not selectors and tuple(src.src) == data and timer == raw.marks(d)
                if any(flags):
                    first = flags.index(1)*d
                    assert tuple(answer) == (data+(0,)*(k*d))[first:first+d]+suffix
                else:
                    assert answer is None
                z.update(multi=sum(flags) > 1, suffix=bool(suffix), no_rows=not k)
    assert z["multi"] and z["hit_empty"] and z["padded"] and z["excess"]
    print("Physical first hits with stale heads", z)


if __name__ == "__main__":
    exhaustive()
    with patch.object(raw, "select", pick):
        raw.arbitrary()
        raw.assembled()
        index.assembled()
