"""Compare every controller callback and charge with the grouped replay.

The fine loop sees only the bit prefix, its suffix and a unary endpoint
clock. Check the storage inequality after every transition, including
partial fields, clock reversals and the pause between the two restores.
Keep each scratch head's free side and meter every read and write,
including the final transfer of each field to its client.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from unittest.mock import patch

spec = spec_from_file_location("control", Path(__file__).with_name("urm-control-audit.py"))
control = module_from_spec(spec)
spec.loader.exec_module(control)
grouped, direct = control.dispatch, control.direct


class Head:
    """One physical stack, initially fresh. Its extent never shrinks."""

    def __init__(self, bits=()):
        self.live, self.free = deque(bits), deque()
        self.peak = len(self.live)
        self.moves = 0

    def __len__(self):
        return len(self.live)

    def pop(self):
        bit = self.live.popleft()
        self.free.appendleft(bit)
        self.moves += 1
        return bit

    def push(self, bit):
        if self.free:
            self.free.popleft()
        self.live.appendleft(bit)
        self.moves += 1

    def drain(self):
        return bytes(self.pop() for _ in range(len(self)))

    def observe(self):
        self.peak = max(self.peak, len(self))
        assert len(self)+len(self.free) == self.peak
        return self.peak


def fine(bits, width, stats, *, clock=None, source=None):
    xs = source.live if source is not None else deque(bits)
    free = source.free if source is not None else deque()
    initial = bytes(free)
    assert bytes(xs) == bytes(bits)
    stack, field, names = Head(), Head(), Head()
    c, d = Head([1]*width if clock is None else clock), Head()
    heads = (stack, field, names, c, d)
    assert bytes(c.live) == bytes([1])*width

    def read():
        x = xs.popleft()
        free.appendleft(x)
        if source is not None:
            source.moves += 1
        return x

    pc, bill, direction, steps = "down", 4, None, 0
    reserves = {"single": 4, "first": 2, "second": 3, "word1": 3, "word2": 3}
    credit = {"single": 4, "first": 2, "second": 2, "word1": 1, "word2": 1, "done": 2}
    weight = {"single": 15, "first": 14, "second": 15, "word1": 12, "word2": 12}

    offset = {"down": 1, "up": 2, "single": 1, "first": 1, "second": 1,
              "word1": 6, "word2": 5, "names": 2, "slots": 2, "unary": 2}

    def measure():
        return 0 if pc == "done" else 9*len(xs)+len(stack)+offset[pc]

    def space():
        return (len(stack)+3*len(xs)+len(c)+len(d)+len(field)+len(names)
                + reserves.get(pc, 0))

    def push(*digits):
        for bit in reversed(digits):
            stack.push(bit)

    def allowance():
        return len(stack)+4*(len(field)+len(names))+credit.get(pc, 0)

    def potential():
        return 4*len(stack)+8*(len(field)+len(names))+9*len(xs)+weight.get(pc, 0)

    def motion():
        return 2*(len(bits)-len(xs)+sum(h.moves for h in heads))

    def observe():
        assert len(c)+len(d) == width and (c is heads[4]) == (pc == "word2")
        size = sum(h.observe() for h in heads)
        assert 2*size <= 8+9*(len(bits)-len(xs))+4*width
        return size

    push(0, 0)
    observe()
    assert motion() == bill == 4

    while pc != "done":
        before, rank, event = space(), measure(), None
        old_motion, saved, budget = motion(), allowance(), potential()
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
                d.push(1)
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
            a, b = stack.pop(), stack.pop()
            if not a and not b:
                cost, pc = 6, "done"
            elif not a:
                # Rewrite the join return 01 to 10 on the same head.
                push(1, 0)
                cost, pc, event = 10, "down", ("left",)
            elif not b:
                cost, event = 6, ("right",)
            elif not stack.pop():
                cost, pc = 9, "names"
            else:
                direction = stack.pop()
                cost, pc = 12, "unary"
        else:
            assert pc in ("names", "unary", "slots")
            if stack.pop():
                (names if pc == "names" else field).push(stack.pop())
                cost = 7
            else:
                cost = 3
                if pc == "names":
                    pc = "slots"
                elif pc == "slots":
                    event, pc = ("edge", field.drain(), names.drain()), "up"
                else:
                    event, pc = ("drop" if direction else "add", field.drain()), "up"
        assert 0 < cost <= 15 and space() <= before
        spent = motion()-old_motion
        assert 2*spent+allowance() <= 2*cost+saved
        assert potential() <= budget
        retained = observe()
        stats["max_motion"] = max(stats["max_motion"], spent)
        stats["borrowed"] += spent > cost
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
            assert bytes(c.live) == bytes([1])*width and not (d or field or names)
            yield event
    assert not (stack or d or field or names) and bytes(c.live) == bytes([1])*width
    used = len(bits)-len(xs)
    assert steps+4 <= bill <= 19*used
    assert bytes(free) == bytes(bits[:used][::-1])+initial
    assert bytes(xs) == bytes(bits[used:])
    assert motion() <= bill
    stats.update(cases=1, steps=steps, work=bill, consumed=used, motion=motion(), retained=retained)
    stats["retained_peak"] = max(stats["retained_peak"], retained)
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
