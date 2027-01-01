"""Run the return controller on actual allocator outputs and arbitrary suffixes.

Only the comparison reads the reference tree. The writer and interpreter
checks reuse the direct and through harnesses, including the trial logic.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


through, reloads = map(load, ("through", "reload"))
direct = through.direct
tag = direct.tag


def dispatch(bits, v, totals):
    """One yield per dispatch. Charge the two initial pushes separately."""
    stream, stack, clock = deque(bits), [0, 0], [1]*v
    down, work, high, steps = True, 4, 2, 0

    def pop(source):
        nonlocal work
        work += 3
        return source.popleft() if source is stream else source.pop()

    def push(*xs):
        nonlocal work
        for x in reversed(xs):
            stack.append(x)
            work += 2

    def save_tag():
        while True:
            x = pop(stream)
            push(1, x)
            if not x:
                return

    def word():
        nonlocal clock, work
        other = []
        while clock:
            assert pop(clock) == 1
            other.append(1)
            work += 2
            push(1, pop(stream))
        work += 1
        clock = other

    def restore():
        nonlocal work
        field = deque()
        while pop(stack):
            # A payload bit has no branch, only the marker is tested.
            field.appendleft(stack.pop())
            work += 4
        return bytes(field)

    def room():
        return len(stack)+3*len(stream)+len(clock)

    while True:
        before = room()
        steps += 1
        if down:
            a, b = pop(stream), pop(stream)
            if not a and not b:
                event, down = ("leaf",), False
            elif not a:
                push(0, 1)
                event = ("two",)
            elif not b:
                d = pop(stream)
                push(0)
                save_tag()
                push(1, 1, 1, d)
                event = ("one",)
            else:
                push(0)
                save_tag()
                save_tag()
                push(0)
                word()
                word()
                push(1, 1, 0)
                event = ("one",)
        else:
            a, b = pop(stack), pop(stack)
            if not a and not b:
                assert not stack and clock == [1]*v
                assert work <= 19*(len(bits)-len(stream))
                totals.update(cases=1, ticks=steps, work=work, consumed=len(bits)-len(stream))
                totals["stack"] = max(totals["stack"], high)
                yield "done", bytes(stream), work
                return
            if not a:
                push(1, 0)
                event, down = ("left",), True
            elif not b:
                event = ("right",)
            elif not pop(stack):
                names = restore()
                event = "edge", restore(), names
            else:
                event = ("drop" if pop(stack) else "add"), restore()
        assert room() <= before and clock == [1]*v
        high = max(high, len(stack))
        yield event


def expect(node, v):
    op, children = node
    kind = op[0]
    if kind == "leaf":
        return [("leaf",)], 6
    first, fee = expect(children[0], v)
    if kind == "join":
        second, more = expect(children[1], v)
        return [("two",), *first, ("left",), *second, ("right",)], fee+more+26
    if kind == "edge":
        fields = tag(op[1])+tag(op[2])
        names = bytes(bit for x in op[3] for bit in direct.gate.wires(v, x))
        last = kind, fields, names
        fee += 14*len(fields)+19*len(names)+33
    else:
        last = kind, tag(op[1])
        fee += 14*len(last[1])+34
    return [("one",), *first, last], fee


def stress():
    totals = Counter()
    leaf = bytes([0, 0])
    for v in range(1, 5):
        fields = [bytes([1, 0, d])+tag(x) for d, x in product(range(2), range(3))]
        fields += [bytes([1, 1])+tag(x)+tag(y)+bytes(names)
                   for x, y in product(range(3), repeat=2)
                   for names in product(range(2), repeat=2*v)]
        for h in fields:
            # Both return directions, coincident slots, every endpoint bit,
            # an empty subtree on the right and a nontrivial caller suffix.
            src = bytes([0, 1])+h+leaf+bytes([0, 1])+leaf+h+leaf
            tree, _, _, rest = direct.prod.read(src, 0, 3, v, 1, 7)
            assert not rest
            trace, cost = expect(tree, v)
            for tail in (b"", h, bytes([0, 0, 1])):
                result = list(dispatch(src+tail, v, totals))
                assert len(result) == 14 and result[:-1] == trace
                assert result[-1] == ("done", tail, cost+10)
    print("Synthetic returns", totals)


def replay(sessions):
    atlas = through.delivery.allocation if sessions else direct.slot.allocation
    original, baseline = atlas.translate, direct.direct
    control, forks, pending = Counter(), Counter(), []

    def translate(bits, v, b, depth):
        out, dense, stats = original(bits, v, b, depth)
        assert not pending and stats["nodes"] == depth
        fee = sum(stats[key] for key in ("inputs", "gates", "tag probes", "outputs"))
        pending.append((bytes(out)+bytes(dense), bytes(dense), depth, fee))
        return out, dense, stats

    def controlled(tree, param, clocks, v, s, m, stats, scans, writer, waits, tail):
        bits, dense, depth, fee = pending.pop()
        seen = []

        def driver(archive, close):
            current, held = None, b""
            for event in dispatch(bits, v, control):
                seen.append(event)
                kind = event[0]
                if kind == "done":
                    assert not held and current is not None
                    assert event[1] == dense and len(seen) == 2*depth
                    assert fee+event[2]+len(seen) <= 22*fee
                    control.update(allocation=fee)
                elif kind in ("one", "two", "leaf"):
                    assert current is None
                    archive.tag(kind != "leaf")
                    archive.tag(kind == "two")
                    if kind == "leaf":
                        current = close(("leaf",), [], None)
                elif kind == "left":
                    held, rest = direct.shift(clocks[0], current, held, waits)
                    waits["high"] = max(waits["high"], len(held))
                    assert not rest
                    current = None
                elif kind == "right":
                    left, held = direct.shift(clocks[0], held, b"", waits)
                    current = close(("join",), [left, current], None)
                else:
                    field = event[1]
                    i = field.index(0)
                    op = kind, i
                    if kind == "edge":
                        j = field.index(0, i+1)-i-1
                        words = event[2]
                        assert len(words) == 2*v and len(field) == i+j+2
                        op = kind, i, j, (direct.gate.value(words[:v]), direct.gate.value(words[v:]))
                    else:
                        assert len(field) == i+1
                    src = reloads.Source(field, ())

                    def refresh():
                        renewed, made, price = src.refresh(forks)
                        assert renewed is src
                        return made, price

                    current = close(op, [current], refresh)

        out = baseline(None, param, clocks, v, s, m, stats, scans, writer, waits, tail, driver)
        trace, price = expect(tree, v)
        assert seen[:-1] == trace and seen[-1] == ("done", dense, price+10)
        assert stats["drops"]+stats["edges"] == forks["forks"]
        return out

    with patch.object(atlas, "translate", translate), patch.object(direct, "direct", controlled):
        (through.replay if sessions else direct.replay)()
    assert not pending and control["cases"] == (9 if sessions else 13)
    print("Dispatch", control, "tag reuse", forks)
    print("Additional units", forks["work"]+control["allocation"]+control["work"]+control["ticks"])


if __name__ == "__main__":
    stress()
    replay(False)
    replay(True)
