"""Replay one instruction on only the input bits its reads expose.

Stacks here are tuples with the top first. The 36 words below are the
alphabet of the empty-input Python run. The examples realize those words
on representative labels, not necessarily at their original positions.
"""
from itertools import product

from check_paired_front import read_program
from check_paired_full import wiring
from check_step_witness import Witness
from check_width import primitive


WORDS = {5, 6, 7, 8, 9, 28, 29, 33, 39, 128, 129, 158, 159, 163, 164, 168,
         183, 184, 188, 189, 198, 199, 698, 699, 793, 794, 818, 819, 899,
         919, 923, 924, 948, 949, 4594, 4749}


def fronts(keys, path):
    need = dict.fromkeys(keys, ())
    for k, d in reversed(path):
        if k not in need or type(d) is not int or not 0 <= d < 5:
            raise ValueError("invalid addressed digit")
        if d >= 3:
            need[k] = need[k][1:]
        elif d:
            need[k] = (d == 2,) + need[k]
    return need


def issue(code, source):
    stacks = source.copy()
    actions = []
    bit = None
    while True:
        op, *args = code
        if op in (".jump", ".halt"):
            pc = None if op == ".halt" else bit if args[0] == "b" else args[0]
            return pc, tuple(actions), stacks
        k = args[0]
        stacks.setdefault(k, ())
        if op == ".take":
            bit = stacks[k][0] if stacks[k] else None
            stacks[k] = stacks[k][1:]
            actions.append((k, 0 if bit is None else 1+bit))
            code = args[1][bit]
        else:
            assert op == ".put"
            b = bit if args[1] == "b" else args[1]
            assert type(b) is bool
            stacks[k] = (b,) + stacks[k]
            actions.append((k, 3+b))
            code = args[2]


def replay(code, source, pc, path, target):
    small = fronts(source, path)
    tail = {k: source[k][len(v):] for k, v in small.items()}
    if any(small[k]+tail[k] != source[k] for k in source):
        raise ValueError("wrong source prefix")
    # A miss on the short stack would be spurious with a hidden suffix.
    if any(d == 0 and tail[k] for k, d in path):
        raise ValueError("hidden input at a failed read")
    jump, seen, result = issue(code, small)
    if (jump, seen) != (pc, path):
        raise ValueError("different actions or exit")
    if {k: result[k]+tail[k] for k in source} != target:
        raise ValueError("different restored stacks")
    return small


def exercise(code, source):
    pc, path, target = issue(code, source)
    small = replay(code, source, pc, path, target)
    for k, prefix in small.items():
        if prefix:
            shortened = {**small, k: prefix[:-1]}
            assert issue(code, shortened)[1] != path
    return path


def exhaustive():
    # All straight-line read/push programs of length at most four on
    # two keys. Up to the read count every possible source is included.
    # A longer stack differs only by an untouched suffix.
    alphabet = list(product("xy", (None, False, True)))
    inputs = [[xs for i in range(n+1) for xs in product((False, True), repeat=i)]
              for n in range(5)]
    tests, paths = 0, set()
    for size in range(5):
        for ops in product(alphabet, repeat=size):
            code = (".jump", "b")
            for k, b in reversed(ops):
                if b is None:
                    code = (".take", k, dict.fromkeys((None, False, True), code))
                else:
                    code = (".put", k, b, code)
            for x, y in product(*(inputs[ops.count((k, None))] for k in "xy")):
                paths.add(exercise(code, {"x": x, "y": y}))
                tests += 1
    return tests, len(paths)


def labels():
    """Parsed record and counter labels, then small arithmetic trees."""
    yield from read_program(wiring("tb")).values()
    for b in (False, True):
        yield primitive("put", "out", b)[1]
    yield primitive("copyAll", "pw", "qw", "t1")[1][1]
    for predicate in (("==", ".eq"), ("!=", ".eq")):
        yield primitive("cmpFlow", "c2", "kc", "cx", "cxd", "ne", predicate)[1][1]

    # Model ripple addition, a column with a zero factor bit, and the
    # failed operand read of a division comparison writing the quotient.
    for c in (False, True):
        ripple = {None: (".jump", "finish")}
        column = {None: (".jump", "rewind")}
        compare = {None: (".put", "quo", c, (".jump", ("back", c)))}
        for a in (False, True):
            add, mul, test = ({None: (".halt",)} for _ in range(3))
            for b in (False, True):
                carry, out = divmod(a+b+c, 2)
                add[b] = (".put", "saved", bool(out), (".jump", ("add", carry)))
                mul[b] = (".put", "saved", a, (".put", "result", c, (".jump", ("mul", b))))
                # Comparison with incoming a=false and equality flag c.
                label = ("compare", b, False if a else c)
                test[b] = (".put", "saved", a, (".put", "result", b, (".jump", label)))
            compare[a] = (".take", "acc", test)
            ripple[a] = (".take", "rhs", add)
            column[a] = (".take", "acc", mul)
        yield ".take", "lhs", ripple
        yield ".take", "operand", column
        yield ".take", "operand", compare
    zero = (".put", "saved", "b", (".put", "out", False, (".jump", "zero")))
    yield ".take", "rhs", {None: (".jump", "back"), False: zero, True: zero}


def representatives():
    def branches(code, source):
        op, *args = code
        if op == ".take":
            k, choices = args
            for b, child in choices.items():
                assert k not in source
                yield from branches(child, {**source, k: () if b is None else (b, True, False)})
        elif op == ".put":
            yield from branches(args[2], {args[0]: (False, True), **source})
        else:
            yield source

    found = set()
    for code in labels():
        for source in branches(code, {"untouched": (True,)}):
            z = 1
            for _, d in exercise(code, source):
                z = 5*z+d
            # Compare with the existing right-top interpreter as well.
            m = Witness([])
            m.stacks.update({k: list(reversed(v)) for k, v in source.items()})
            pc, _, target = issue(code, source)
            assert m.issue(code) == pc and m.codes == [z]
            assert m.contents() == {k: list(v) for k, v in target.items() if v}
            found.add(z)
    assert WORDS <= found, WORDS-found
    return len(WORDS)


def malformed():
    code = (".take", "x", {None: (".halt",), True: (".jump", "yes"), False: (".jump", "no")})
    src = {"x": (True,), "y": ()}
    pc, path, dst = issue(code, src)
    bad = [(None, (("x", 0),), src), ("no", path, dst), (pc, path, src),
           (pc, path, {**dst, "y": (False,)})]
    bad.extend((pc, p, dst) for p in [(), path+path, (("y", 2),), (("other", 2),),
                                       (("x", 1),), (("x", -1),), (("x", 5),)])
    for receipt in bad:
        try:
            replay(code, src, *receipt)
        except ValueError:
            continue
        raise AssertionError(receipt)
    return len(bad)


def check():
    if not __debug__:
        raise RuntimeError("enable assertions")
    return (*exhaustive(), representatives(), malformed())


if __name__ == "__main__":
    from check_paired_full import observe
    print("Examples, paths, paired words, rejected receipts:", check(), flush=True)
    assert set(dict(observe())[49]) == WORDS
    print("Matched the full empty-input alphabet.")
