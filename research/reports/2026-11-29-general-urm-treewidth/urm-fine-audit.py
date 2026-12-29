"""Compare every controller callback and charge with the grouped replay.

The fine loop sees only the bit prefix, its suffix and a unary endpoint
clock. Check the storage inequality after every transition, including
partial fields, clock reversals and the pause between the two restores.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from unittest.mock import patch

spec = spec_from_file_location("control", Path(__file__).with_name("urm-control-audit.py"))
control = module_from_spec(spec)
spec.loader.exec_module(control)
grouped, direct = control.dispatch, control.direct


def fine(bits, width, stats, *, clock=None, source=None):
    xs = source.live if source is not None else deque(bits)
    free = source.free if source is not None else deque()
    initial = bytes(free)
    assert bytes(xs) == bytes(bits)
    stack = deque([0, 0])

    def read():
        x = xs.popleft()
        free.appendleft(x)
        if source is not None:
            source.moves += 1
        return x

    c = [1]*width if clock is None else list(clock)
    d, field, names = [], deque(), b""
    pc, bill, direction, steps = "down", 4, None, 0
    reserves = {"single": 4, "first": 2, "second": 3, "word1": 3, "word2": 3}

    offset = {"down": 1, "up": 2, "single": 1, "first": 1, "second": 1,
              "word1": 6, "word2": 5, "names": 2, "slots": 2, "unary": 2}

    def measure():
        return 0 if pc == "done" else 9*len(xs)+len(stack)+offset[pc]

    def space():
        return (len(stack)+3*len(xs)+len(c)+len(d)+len(field)+len(names)
                + reserves.get(pc, 0))

    def push(*digits):
        stack.extendleft(reversed(digits))

    while pc != "done":
        before, rank, event = space(), measure(), None
        unread = len(xs)
        if pc == "down":
            a, b = read(), read()
            if not a and not b:
                cost, pc, event = 6, "up", ("leaf",)
            elif not a:
                push(0, 1)
                cost, event = 10, ("two",)
            elif not b:
                direction = read()
                push(0)
                cost, pc = 11, "single"
            else:
                push(0)
                cost, pc = 8, "first"
        elif pc in ("single", "first", "second"):
            x = read()
            push(1, x)
            cost = 7
            if not x:
                if pc == "single":
                    push(1, 1, 1, direction)
                    cost, pc, event = 15, "down", ("one",)
                elif pc == "first":
                    pc = "second"
                else:
                    push(0)
                    cost, pc = 9, "word1"
        elif pc in ("word1", "word2"):
            if c:
                assert c.pop() == 1
                d.append(1)
                push(1, read())
                cost = 12
            else:
                c, d = d, c
                if pc == "word1":
                    cost, pc = 1, "word2"
                else:
                    push(1, 1, 0)
                    cost, pc, event = 7, "down", ("one",)
        elif pc == "up":
            a, b = stack.popleft(), stack.popleft()
            if not a and not b:
                cost, pc = 6, "done"
            elif not a:
                push(1, 0)
                cost, pc, event = 10, "down", ("left",)
            elif not b:
                cost, event = 6, ("right",)
            elif not stack.popleft():
                cost, pc = 9, "names"
            else:
                direction = stack.popleft()
                cost, pc = 12, "unary"
        else:
            assert pc in ("names", "unary", "slots")
            if stack.popleft():
                field.appendleft(stack.popleft())
                cost = 7
            else:
                cost = 3
                if pc == "names":
                    names, pc = bytes(field), "slots"
                elif pc == "slots":
                    event, pc = ("edge", bytes(field), names), "up"
                    names = b""
                else:
                    event, pc = ("drop" if direction else "add", bytes(field)), "up"
                field.clear()
        assert 0 < cost <= 15 and space() <= before
        taken = unread-len(xs)
        assert 0 <= taken <= 3 and 2*taken <= cost
        assert len(xs)+len(free) == len(bits)+len(initial)
        assert 2*(len(bits)-len(xs)) <= bill-4+cost
        stats[f"read_{taken}"] += 1
        assert measure() < rank
        steps += 1
        bill += cost
        stats["max_cost"] = max(stats["max_cost"], cost)
        stats["fields"] = max(stats["fields"], len(names)+len(field))
        if event:
            assert c == [1]*width and not (d or field or names)
            yield event
    assert not (stack or d or field or names) and c == [1]*width
    used = len(bits)-len(xs)
    assert steps+4 <= bill <= 19*used
    assert bytes(free) == bytes(bits[:used][::-1])+initial
    assert bytes(xs) == bytes(bits[used:])
    stats.update(cases=1, steps=steps, work=bill, consumed=used)
    yield "done", bytes(xs), bill


def compare(stats):
    def dispatch(bits, v, totals):
        for a, b in zip(fine(bits, v, stats), grouped(bits, v, totals), strict=True):
            assert a == b
            yield a
        assert all(stats[k] == totals[k] for k in ("work", "consumed", "cases"))
    return dispatch


def replay():
    stats, calls = Counter(), Counter()
    with patch.object(control, "dispatch", compare(stats)):
        control.stress()
    assert stats["cases"] == 9252 and stats["max_cost"] == 15
    print("Fine synthetic returns", stats)
    stats.clear()
    dispatch = compare(stats)
    for edges, bags in direct.slot.loads.fixtures():
        q = max((x for bag in bags for x in bag), default=-1)+1
        tree = direct.prod.link.radix.normalize(q, edges, bags, [None]+[0]*(len(bags)-1))
        b = max(1, max(len(node.bag) for node in tree))
        v, s = max(1, q.bit_length()), max(1, len(edges).bit_length())+8
        data = direct.slot.allocation.named(tree, v, len(tree)-1)
        tail = bytes(q*(q+1)//2*(4+s))
        out, rest, _ = direct.slot.allocation.translate(data+tail, v, b, len(tree))
        result = list(dispatch(bytes(out)+bytes(rest), v, calls))
        assert len(result) == 2*len(tree) and result[-1][:2] == ("done", tail)
    assert stats["cases"] == 13 and calls["ticks"] == 258 and stats["work"] == 9960
    print("Fine allocator outputs", stats)


if __name__ == "__main__":
    replay()
