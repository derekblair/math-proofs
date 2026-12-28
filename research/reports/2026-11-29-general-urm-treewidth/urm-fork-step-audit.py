"""Replay ForkStep, the return loop and the two-turn prepend.

Both sides of each head are nearest bit first. Compare all live and vacant
cells to direct word formulas, including at nonempty scratch inputs. The
rank, capacity and two counters are observations outside the dispatcher.
"""
from collections import Counter
from itertools import product


BLANK = ((), ())
STALE = ((), (0,), (1,), (1, 0, 1, 0))
MODES = ("copy", "zero", "one", "last", "mask0", "mask1")
POINTS = ({("read",), ("restore",), ("collect",), ("done",)}
          | {(name, bit) for name in ("mirror", "inspect", "record", "returnBit", "give")
             for bit in (0, 1)}
          | {("gate", a, b) for a, b in product((0, 1), repeat=2)})
TURNS = {("collect",), ("give", 0), ("give", 1), ("done",)}


def words(n):
    return [xs for d in range(n+1) for xs in product((0, 1), repeat=d)]


def cells(h):
    return len(h[0])+len(h[1])


def pop(h):
    live, free = h
    if not live:
        return None, h
    return live[0], (live[1:], live[:1]+free)


def push(b, h):
    return (b,)+h[0], h[1][1:]


def rank(op, kept, left, right):
    pending = 2*len(right[0])
    if op == "done":
        return 0
    if op in ("collect", "give"):
        return pending+(1 if op == "collect" else 2)
    pending += 2*len(left[0])
    if op in ("restore", "returnBit"):
        return pending+(2 if op == "restore" else 3)
    delay = {"read": 0, "mirror": 8, "inspect": 5, "gate": 4, "record": 3}
    return pending+9*len(kept[0])+3+delay[op]


def run(mode, heads, cap, seen, *, turn=False, first=False):
    kept, made, left, right = heads
    pc = ("collect",) if turn else ("read",)
    actions = work = gates = peak = 0
    previous = None
    while True:
        op = pc[0]
        state = first, rank(op, kept, left, right)
        assert previous is None or state < previous
        previous = state
        occupied = cells(kept)+cells(made)+cells(left)+cells(right)
        assert peak <= occupied <= cap
        peak = occupied
        assert pc in POINTS
        if turn:
            assert pc in TURNS and left == BLANK
        seen.add(pc)
        if op == "done":
            break
        actions += 1
        if op == "read":
            b, kept = pop(kept)
            pc = ("restore",) if b is None else ("mirror", b)
            work += 1 if b is None else 3
        elif op == "mirror":
            left = push(pc[1], left)
            pc = ("inspect", pc[1])
            work += 2
        elif op == "inspect":
            last = int(not kept[0])
            if mode in ("mask0", "mask1"):
                pc = ("gate", int(mode == "mask1"), pc[1])
            else:
                pc = ("record", {"copy": pc[1], "one": 1, "zero": 0, "last": last}[mode])
            work += 1
        elif op == "gate":
            pc = ("record", pc[1] & pc[2])
            gates += 1
            work += 1
        elif op == "record":
            right = push(pc[1], right)
            pc = ("read",)
            work += 2
        elif op == "restore":
            b, left = pop(left)
            pc = ("collect",) if b is None else ("returnBit", b)
            work += 1 if b is None else 3
        elif op == "returnBit":
            kept = push(pc[1], kept)
            pc = ("restore",)
            work += 2
        elif op == "collect":
            b, right = pop(right)
            work += 1 if b is None else 3
            if b is not None:
                pc = ("give", b)
            elif first:
                kept, made, right = right, kept, made
                first = False
            else:
                pc = ("done",)
        else:
            assert op == "give"
            made = push(pc[1], made)
            pc = ("collect",)
            work += 2
    assert peak == cap and not first
    return (kept, made, left, right), actions, work, gates


def forks():
    stats, seen = Counter(), set()
    for xs, f, g, l, r in product(words(5), STALE, STALE, STALE, STALE):
        d = len(xs)
        initial = ((xs, f), ((), g), ((), l), ((), r))
        peak = d+len(f)+sum(max(d, len(h)) for h in (g, l, r))
        zeros = (0,)*d
        last = (0,)*(d-1)+(1,) if d else ()
        for mode in MODES:
            ys = {"copy": xs, "zero": zeros, "one": (1,)*d, "last": last,
                  "mask0": zeros, "mask1": xs}[mode]
            b = int(mode.startswith("mask"))
            out, actions, work, gates = run(mode, initial, peak, seen)
            assert out == ((xs, f), (ys, g[d:]), ((), xs+l[d:]), ((), ys+r[d:]))
            assert (actions, work, gates) == ((8+b)*d+3, (18+b)*d+3, b*d)
            stats.update(cases=1, empty=not d, actions=actions, work=work, gates=gates)
    assert seen == POINTS and len(seen) == 18
    print("Forks in six modes", stats, "points", len(seen))


def turns():
    stats, seen = Counter(), set()
    for xs, ds, f, g in product(words(5), words(3), STALE, STALE):
        d = len(xs)
        initial = (BLANK, (ds, g), BLANK, (xs, f))
        peak = d+len(f)+len(ds)+max(d, len(g))
        out, actions, work, gates = run("copy", initial, peak, seen, turn=True)
        assert out == (BLANK, (xs[::-1]+ds, g[d:]), BLANK, ((), xs[::-1]+f))
        assert (actions, work, gates) == (2*d+1, 5*d+1, 0)
        stats.update(cases=1, empty=not d, actions=actions, work=work)
    assert seen == TURNS
    print("Single turns", stats, "points", len(seen))


def prepends():
    stats, seen = Counter(), set()
    for xs, ds, ts, f, g, h in product(words(4), words(3), ((), (0,), (1, 0)),
                                        STALE, STALE, STALE):
        d, k = len(xs), len(xs)+len(ts)
        initial = ((ds, h), (ts, g), BLANK, (xs, f))
        peak = d+len(f)+len(ts)+max(d, len(g))+len(ds)+max(k, len(h))
        out, actions, work, gates = run("copy", initial, peak, seen, turn=True, first=True)
        prefix = ts[::-1]+xs
        assert out == (((), xs[::-1]+f), (prefix+ds, h[k:]), BLANK, ((), prefix+g[d:]))
        assert (actions, work, gates) == (2*(d+k)+2, 5*(d+k)+2, 0)
        if not ts:
            assert out[1][0] == xs+ds and (actions, work) == (4*d+2, 10*d+2)
        stats.update(cases=1, empty=not d, empty_scratch=not ts, actions=actions, work=work)
    assert seen == TURNS
    print("Two turns with a role switch", stats, "points", len(seen))


if __name__ == "__main__":
    forks()
    turns()
    prepends()
