"""Compare nine-head elementary selection against each grouped transition.

Reuse the six-head Python reader and the existing grouped selector. Compare
all live and free sides at every grouped boundary, even after a second call.
Check cells and action counts separately at every elementary pause.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


room = load("room")
needle = load("needle")
control, Head = room.control, room.Head


def actions(m):
    """Yield one charge per action and return at the grouped boundary."""
    p, pc = m.pack, m.pc
    if pc == control.NEXT:
        b = m.rows.get()
        if b is None:
            m.pc = control.REWIND
            yield 1
            return
        yield 3
        neg = not m.locked
        yield 1
        m.take = bool(b) and neg
        yield 1
        m.locked = m.locked or bool(b)
        m.pc = control.GATHER
        yield 1
    elif pc in (control.GATHER, control.DELIVER):
        heads = p.clock, p.source, p.saved, p.fresh, p.held, p.ordered
        point = needle.CLOCK if pc == control.GATHER else needle.DELIVER
        while True:
            point, cost = needle.step(point, heads)
            yield cost
            if point in (needle.CLOCK, needle.DELIVER, needle.STOP):
                break
        if point == needle.STOP:
            m.pc = control.KEEP if m.take else control.DROP
        else:
            m.pc = control.GATHER if point == needle.CLOCK else control.DELIVER
    elif pc in (control.KEEP, control.DROP):
        b = p.ordered.get()
        if b is None:
            p.clock, p.fresh = p.fresh, p.clock
            m.pc = control.NEXT
            yield 1
            return
        yield 3
        if pc == control.KEEP:
            p.stack.put(b)
            yield 2
    else:
        assert pc in (control.REWIND, control.OUTPUT)
        src, dst = (p.saved, p.source) if pc == control.REWIND else (p.stack, m.dst)
        b = src.get()
        if b is None:
            m.pc = control.OUTPUT if pc == control.REWIND else control.HALT
            yield 1
            return
        yield 3
        dst.put(b)
        yield 2


def view(m):
    return (m.pc, m.take, m.locked, control.snapshot(m.pack),
            m.rows.live, m.rows.free, m.dst.live, m.dst.free)


def verify(ref, actual, mask, d, data, stats):
    k, n = len(mask), len(data)
    old, new = (control.Controller(p, Head(deque(mask))) for p in (ref, actual))
    old.rows.free = new.rows.free = [1, 0]
    # Each row tape has independent vacated cells.
    new.rows.free = new.rows.free.copy()
    heads = (*actual.heads, new.rows, new.dst)
    used, count, work = room.cells(*heads), 0, 0
    while old.pc != control.HALT:
        fee, paid = old.step(), 0
        for charge in actions(new):
            assert 1 <= charge <= 3
            now = room.cells(*heads)
            assert used <= now <= k+2+2*n+6*d
            used = now
            count += 1
            paid += charge
        assert fee == paid and view(old) == view(new)
        work += paid
        stats["grouped"] += 1
    real, h = min(n, k*d), int(any(mask))
    assert count == 7*k+7*k*d+3*real+3*h*d+3
    assert count <= work == 25*k*d+7*h*d+9*k+3-9*(k*d-real) <= k*(32*d+9)+3
    assert tuple(actual.source.live) == data and new.locked == bool(h)
    start = mask.index(1)*d if h else 0
    assert tuple(new.dst.live) == ((data+(0,)*d)[start:start+d] if h and start < n else (0,)*(d*h))
    stats.update(scans=1, actions=count, work=work, padded=k*d > n, multi=sum(mask) > 1,
                 empty_hit=not d and h)


def main():
    stats = Counter()
    for d, k, n in product(range(4), range(4), range(7)):
        for bits in product((0, 1), repeat=k+n):
            flags, data = bits[:k], bits[k:]
            ref, actual = (room.Pack(room.raw.marks(d), deque(data)) for _ in range(2))
            for p in ref, actual:
                p.saved.free, p.fresh.free, p.stack.free = [1]*n, [0]*d, [1]*d
            for mask in flags, flags[::-1]:
                verify(ref, actual, mask, d, data, stats)
    assert min(stats.values()) > 0
    print("Elementary selector with stale heads and consecutive calls", stats)


if __name__ == "__main__":
    main()
