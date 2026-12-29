"""Exercise the binary dimension fork and two-turn allocator handoff.

ForkStep checks the capacity at every action, including the final stop.
The resulting tapes drive the fine controller in place of the grouped
dispatcher. The named parser, bank and interpreter use existing harnesses.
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


fork, fine, stamp = map(load, ("fork-step", "fine", "stamp"))
control, direct = fine.control, fine.direct


def endpoint(q, stats):
    v = max(1, q.bit_length())
    word = tuple((q >> i) & 1 for i in range(v))
    start = ((word, ()), fork.BLANK, fork.BLANK, fork.BLANK)
    out, steps, work, gates = fork.run("one", start, 4*v, set())
    assert out == ((word, ()), ((1,)*v, ()), ((), word), ((), (1,)*v))
    assert direct.gate.value(out[0][0]) == q
    assert (steps, work, gates) == (8*v+3, 18*v+3, 0)
    stats.update(vertices=q, width=v, clock_steps=steps, clock_work=work)
    return out[1][0], work, sum(map(fork.cells, out))


def place(bits, rest, f, g, h, stats):
    n = len(bits)
    start = ((rest, h), ((), g), fork.BLANK, (bits, f))
    cap = n+len(f)+max(len(g), n)+len(rest)+max(len(h), n)
    out, steps, work, gates = fork.run("copy", start, cap, set(), turn=True, first=True)
    assert out == (((), bits[::-1]+f), (bits+rest, h[n:]), fork.BLANK, ((), bits+g[n:]))
    assert (steps, work, gates) == (4*n+2, 10*n+2, 0)
    stats.update(outline=n, suffix=len(rest), tape_steps=steps, tape_work=work,
                 reused=min(n, len(g))+min(n, len(h)))
    return bytes(out[1][0]), work, sum(map(fork.cells, out))


def synthetic():
    stats = Counter()
    for bits, tail, f, g, h in product(fork.words(4), fork.words(3), fork.STALE,
                                        fork.STALE, fork.STALE):
        tape, _, cells = place(bits, tail, f, g, h, stats)
        assert tape == bytes(bits+tail)
        assert cells <= 3*len(bits)+len(tail)+len(f)+len(g)+len(h)
        stats.update(cases=1, dirty=bool(f or g or h), empty=not bits)
    assert stats["cases"] == 29760
    print("Two-turn placement", stats)

    stats, steps, grouped = Counter(), Counter(), Counter()
    counts = set(range(257)) | {(1 << k)+d for k in range(9, 129) for d in (-1, 0, 1)}
    for q in sorted(counts):
        v = max(1, q.bit_length())
        clock, fee, space = endpoint(q, stats)
        assert space == 4*v
        # Exercise every bit of the new clock in both directions.
        names = tuple(direct.gate.wires(v, max(q-1, 0))) + tuple(direct.gate.wires(v, q//2))
        bits = (1, 1, 0, 1, 0)+names+(0, 0)
        tail = (1, 0, 1)
        tape, work, cells = place(bits, tail, (), (), (), stats)
        assert cells+space == 4*v+3*len(bits)+len(tail)
        assert work+fee-len(bits) == 9*len(bits)+18*v+5
        got = list(fine.fine(tape, v, steps, clock=clock))
        assert got == list(control.dispatch(bytes(bits+tail), v, grouped))
        assert got[2] == ("edge", bytes((0, 1, 0)), bytes(names))
        assert got[-1][:2] == ("done", bytes(tail))
        stats.update(cases=1)
    assert stats["cases"] == steps["cases"] == grouped["cases"] == 617
    print("Synthetic dimensions and edges", stats, "controller", steps)


def replay(sessions):
    producer = control.through.delivery.producer if sessions else direct.prod
    allocator = control.through.delivery.allocation if sessions else direct.slot.allocation
    allocate, read = allocator.translate, producer.read
    pending, ready = [], []
    stats, steps = Counter(), Counter()

    def translate(bits, v, b, depth):
        outline, suffix, counts = allocate(bits, v, b, depth)
        fee = sum(counts[k] for k in ("inputs", "gates", "tag probes", "outputs"))
        assert not pending and not ready
        assert counts["outputs"] == len(outline) and counts["inputs"]+len(suffix) == len(bits)
        # Hand off the output from the single stack, with no second
        # allocator run downstream. Only the comparison uses outline.
        tree, rest = stamp.parse(bits, v, depth)
        out = stamp.Stamp((), b"")
        seen = stamp.write(tree, v, b, out)
        assert rest == suffix and seen["gates"] == counts["gates"]
        out.check(outline, b"", b"", counts["tag probes"], seen["single"]+2*seen["edges"])
        delta = out.cost-out.probes
        assert delta == 3*out.probes+2*len(out.live)+out.addresses <= 3*fee
        stats.update(addresses=out.addresses, probes=out.probes, stamp_delta=delta)
        pending.append((tuple(out.live), tuple(rest), fee, len(bits), delta))
        return bytearray(out.live), rest, counts

    def reader(bits, q, b, v, s, depth):
        outline, suffix, fee, size, delta = pending.pop()
        clock, init, space = endpoint(q, stats)
        tape, work, cells = place(outline, suffix, (), (), (), stats)
        assert tape == bits and v == len(clock) and q <= size
        n = len(outline)
        extra = delta+init+work-n
        assert extra == delta+9*n+18*v+5 <= 12*fee+18*v+5
        assert cells+space == 3*n+len(suffix)+4*v <= 3*fee+size+4*v
        stats["peak"] = max(stats["peak"], cells+space)
        stats.update(cases=1, allocation=fee, extra=extra, setup=fee+extra)
        ready.append((tape, clock))
        return read(tape, q, b, v, s, depth)

    def dispatch(bits, v, totals):
        tape, clock = ready.pop()
        actual = fine.fine(tape, v, steps, clock=clock)
        for event, expected in zip(actual, fine.grouped(bits, v, totals), strict=True):
            assert event == expected
            yield event
        assert all(steps[k] == totals[k] for k in ("cases", "consumed", "work"))

    with patch.object(allocator, "translate", translate), patch.object(producer, "read", reader), \
            patch.object(control, "dispatch", dispatch):
        control.replay(sessions)
    assert not pending and not ready
    assert stats["cases"] == steps["cases"] == (9 if sessions else 13)
    assert stats["outline"] == steps["consumed"]
    assert stats["allocation"] == (3862 if sessions else 9522)
    assert stats["extra"] == (5095 if sessions else 9497)
    assert steps["work"] == (5249 if sessions else 9960)
    print("Named setup" if sessions else "Allocator setup", stats, "controller", steps)


if __name__ == "__main__":
    synthetic()
    replay(False)
    replay(True)
