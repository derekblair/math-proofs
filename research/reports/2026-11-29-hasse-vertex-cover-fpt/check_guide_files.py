"""Corroborate strict width guides on ordered, run-length encoded files.

Use the parsed local instruction trees, including the search for a first
return. The route checks packet boundaries and never supplies a new file.
These grouped tests earn no individual coverage and do not test the two
embeddings of the labels into the paired controller.
"""
from random import Random

from check_flow import unary_labels
from check_steps import width_program
from check_width_packets import packets
from check_width_route import KEYS, route


# Guide tags are independent of row counts. Two cycles have count one
# at scale three on the empty input.
CYCLES = {2, 6, 9}


class Rejected(ValueError):
    """The proposed band, guide or predicted file failed its guard."""


# A file is a tuple of (key, tape) pairs. A tape is a tuple of
# (bit, base, slope) triples with the top block first.
def read(file, key):
    return next((tape for name, tape in file if name == key), ())


def write(file, key, tape):
    for i, (name, _) in enumerate(file):
        if name == key:
            return file[:i] + ((key, tape),) + file[i+1:]
    return file + ((key, tape),)  # Install even on a missed read.


def at(file, i, fixed=True):
    return tuple((key, tuple((b, a+i*d, 0 if fixed else d) for b, a, d in tape))
                 for key, tape in file)


def predict(src, dst):
    # Lean's two zipWith calls truncate. Keep keys and bits from the left.
    return tuple((key, tuple((b, a, c-a) for (b, a, _), (_, c, _) in zip(s, t)))
                 for (key, s), (_, t) in zip(src, dst))


def pull(tape, length, last):
    if not tape:
        return None, ()
    bit, a, d = tape[0]
    a -= length
    if a == 0 == a+last*d:
        return bit, tape[1:]
    if min(a, a+last*d) <= 0:
        raise Rejected("nonuniform or negative residual")
    return bit, ((bit, a, d),) + tape[1:]


def push(tape, bit, length, last):
    if tape:
        b, a, d = tape[0]
        if bit == b and min(a, a+last*d) > 0:
            return ((b, a+length, d),) + tape[1:]
    return ((bit, length, 0),) + tape


def issue(code, pc, file, length, last):
    """Apply a constant span to rows 0 through last, preserving tape order."""
    if length <= 0 or pc not in code:
        raise Rejected("invalid span or label")
    tree, yes, no = code[pc]
    actions = []
    bit = None
    while tree[0] != ".jump":
        op, key, *args = tree
        tape = read(file, key)
        if op == ".take":
            bit, tape = pull(tape, length, last)
            digit = 0 if bit is None else 1+bit
            tree = args[0][bit]
        else:
            assert op == ".put"
            value = bit if args[0] == "b" else args[0]
            assert type(value) is bool
            tape = push(tape, value, length, last)
            digit = 3+value
            tree = args[1]
        actions.append((key, digit))
        file = write(file, key, tape)
    if length > 1 and len({key for key, _ in actions}) != len(actions):
        raise Rejected("repeated stack in one instruction")
    return (yes if tree[1] else no), file, actions


def word(actions):
    z = 1
    for _, digit in actions:
        z = 5*z + digit
    return z


def first_return(code, start, file, fuel):
    """Search independently of all submitted spans and words."""
    pc = start
    found = []
    for _ in range(fuel):
        target, end, actions = issue(code, pc, file, 1, 0)
        heads = [read(file, key)[0] for key, d in actions if d < 3 and read(file, key)]
        cap = min((a for _, a, _ in heads), default=1)
        length = 1
        if target == pc and cap > 1:
            try:
                ret, wide, path = issue(code, pc, file, cap, 0)
            except Rejected:
                pass  # As in band, retain the successful one-step probe.
            else:
                if ret == pc:
                    length, end, actions = cap, wide, path
        found.append((length, word(actions)))
        pc, file = target, end
        if pc == start:
            return file, found
    raise Rejected("short cycle guide")


def row(code, pc, file, bands, last):
    for length, expected in bands:
        target, file, actions = issue(code, pc, file, length, last)
        if word(actions) != expected:
            raise Rejected("action word")
        if length != 1 and target != pc:
            raise Rejected("band return")
        pc = target
    return pc, file


def cycle(code, pc, file, line, count, bands):
    if count <= 0 or at(line, 0) != file:
        raise Rejected("cycle seed")
    target, end = row(code, pc, line, bands, count-1)
    if target != pc or end != at(line, 1, fixed=False):
        raise Rejected("cycle shift")
    return at(line, count)


def replay(path, plan, initial):
    """Check all packet boundaries and the first and last rows of each cycle."""
    if not __debug__:
        raise RuntimeError("enable assertions")
    code, _, pc, stop = unary_labels(("observe", "width", width_program()), "width")
    original = tuple(k for k, _ in initial)
    parked = tuple(p for p in initial if p[0] not in KEYS)
    assert len(set(original)) == len(original)

    def boundary(pos, label, file):
        assert 0 <= pos <= path.ticks
        assert len({k for k, _ in file}) == len(file)
        if pos == path.ticks:
            assert label == stop
            heights = path.end[0]
        else:
            tree, heights, _ = path.source(pos)
            assert code[label][0] is tree
        assert tuple(k for k, _ in file[:len(original)]) == original
        assert tuple(p for p in file if p[0] not in KEYS) == parked
        for key, height in zip(KEYS, heights, strict=True):
            tape = read(file, key)
            assert all(b is True and a > 0 and d == 0 for b, a, d in tape)
            assert sum(a for _, a, _ in tape) == height

    file, pos = initial, 0
    boundary(pos, pc, file)
    assert len(plan) == 12
    for i, (count, bands) in enumerate(plan):
        stride = sum(n for n, _ in bands)
        if i in CYCLES:
            first, found = first_return(code, pc, file, 5)
            line = predict(file, first)
            file = cycle(code, pc, file, line, count, bands)
            assert found == bands and len(found) == 5 and at(line, 1) == first
            boundary(pos+stride, pc, first)
            boundary(pos+(count-1)*stride, pc, at(line, count-1))
        else:
            if count != 1:
                raise Rejected("flat count")
            pc, file = row(code, pc, file, bands, 0)
        pos += count*stride
        boundary(pos, pc, file)
    assert pos == path.ticks and pc == stop
    assert {k for k, _ in file} == set(original) | set(KEYS)
    return file


def marks(n):
    return ((True, n, 0),) if n else ()


# The inactive source may even have adjacent blocks of equal bits.
REST = (("source", ((True, 1, 0), (True, 1, 0), (False, 2, 0))),
        ("mask", ((False, 17, 0), (True, 10**50, 0), (False, 1, 0))),
        ("core", ()), ("grid", marks(49)), ("counts", ((False, 3, 0),)))


def layouts(m, n):
    live = (("base", marks(m)),) + ((("size", marks(n)),) if n else ())
    empty = tuple((k, ()) for k in KEYS if k != "base" and (k != "size" or not n))
    yield live
    yield (live + empty + REST)[::-1]
    # Exhaust every pattern of missing keys at the smallest scale.
    rng = Random(100*m+n)
    masks = range(1 << len(empty)) if (m, n) == (3, 0) else range(8)
    for mask in masks:
        selected = [p for i, p in enumerate(empty) if mask >> i & 1]
        mixed = tuple((bool(rng.getrandbits(1)), rng.randrange(1, 2**80), 0)
                      for _ in range(rng.randrange(9)))
        file = [*live, *selected, *REST, ("spare", mixed)]
        rng.shuffle(file)
        yield tuple(file)


def fault_checks():
    """Each failure must come from the intended guard."""
    code, _, pc, _ = unary_labels(("observe", "width", width_program()), "width")
    plan = list(packets(3, 0))
    file = (("base", marks(3)),) + REST
    for count, bands in plan[:2]:
        assert count == 1
        pc, file = row(code, pc, file, bands, 0)
    count, bands = plan[2]
    first, found = first_return(code, pc, file, 5)
    line = predict(file, first)
    assert count == 1 and found == bands
    assert cycle(code, pc, file, line, count, bands) == first
    bad_slope = write(line, "grid", ((True, 49, 1),))
    lost_empty = tuple(p for p in line if p[0] != "core")
    split = (("base", marks(3)), ("size", marks(1)+marks(2)))
    assert read(lost_empty, "core") == read(line, "core") == ()
    assert at(bad_slope, 0) == file
    faults = [
        ("short cycle guide", lambda: first_return(code, pc, file, 4)),
        ("cycle seed", lambda: cycle(code, pc, file, line[::-1], count, bands)),
        ("cycle seed", lambda: cycle(code, pc, file, lost_empty, count, bands)),
        ("cycle shift", lambda: cycle(code, pc, file, bad_slope, count, bands)),
        ("action word", lambda: cycle(code, pc, file, line, count, [(1, 5), *bands[1:]])),
        ("band return", lambda: row(code, pc, file, [(2, 39)], 0)),
        ("nonuniform or negative residual", lambda: cycle(code, pc, file, line, count+1, bands)),
        ("nonuniform or negative residual", lambda: replay(route(3, 3), list(packets(3, 3)), split)),
    ]
    for reason, run in faults:
        try:
            run()
        except Rejected as exc:
            assert str(exc) == reason, (reason, str(exc))
        else:
            raise AssertionError(f"missed fault in {reason}")
    return len(faults)


def self_check():
    if not __debug__:
        raise RuntimeError("enable assertions")
    cases = 0
    for m in (3, 4, 5, 66283):
        for n in (*range(6), 10**80+17):
            path = route(m, n)
            plan = list(packets(m, n))
            for initial in layouts(m, n):
                replay(path, plan, initial)
                cases += 1
    return cases, len(CYCLES)*cases, fault_checks()


if __name__ == "__main__":
    print("Ordered files, cycle checks, rejected faults", self_check())
