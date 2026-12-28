"""Replay supplied action words without choosing branches on the live stacks.

The instruction tree supplies the addresses. Check the proposed digits on
their own minimal inputs, then compare only those prefixes with the file.
The dense interpreter supplies the independent exit, path and full stacks.
"""
from itertools import product

from check_paired_columns import stamp
from check_step_front import WORDS, fronts, issue, labels


def word_path(code, z):
    digits = []
    while z >= 5:
        z, d = divmod(z, 5)
        digits.append(d)
    path = []
    for d in reversed(digits):
        op, *args = code
        if op in (".jump", ".halt"):
            break
        path.append((args[0], d))
        if op == ".take":
            code = args[1][{1: False, 2: True}.get(d)]
        else:
            assert op == ".put"
            code = args[2]
    return tuple(path)


def number(path):
    return stamp(*(d for _, d in path))


def reissue(code, source, z):
    path = word_path(code, z)
    if number(path) != z:
        return None
    small = fronts({k for k, _ in path}, path)
    pc, seen, result = issue(code, small)
    if seen != path:
        return None
    target = source.copy()
    for k, prefix in small.items():
        stack = source.get(k, ())
        if stack[:len(prefix)] != prefix:
            return None
        suffix = stack[len(prefix):]
        if (k, 0) in path and suffix:
            return None
        target[k] = result[k]+suffix
    return pc, path, target


def cases():
    letters = list(product("xy", (None, False, True)))
    inputs = [[xs for i in range(n+1) for xs in product((False, True), repeat=i)]
              for n in range(5)]
    for size in range(5):
        for ops in product(letters, repeat=size):
            code = (".jump", "b")
            for k, b in reversed(ops):
                if b is None:
                    code = (".take", k, dict.fromkeys((None, False, True), code))
                else:
                    code = (".put", k, b, code)
            for x, y in product(*(inputs[ops.count((k, None))] for k in "xy")):
                yield code, {"x": x, "y": y}


def check():
    if not __debug__:
        raise RuntimeError("enable assertions")
    accepted = rejected = mutations = trials = 0
    for code, source in cases():
        live = issue(code, source)
        path = live[1]
        z = number(path)
        assert reissue(code, source, z) == live
        small = fronts(source, path)
        for k, b in product("xy", (False, True)):
            more = {**small, k: small[k]+(b,)}
            actual = issue(code, more)
            decoded = reissue(code, more, z)
            if (k, 0) in path:
                assert actual[1] != path and decoded is None
                rejected += 1
            else:
                assert actual[1] == path and decoded == actual
                accepted += 1
        for bad in (0, z+1, 5*z, z//5):
            assert reissue(code, source, bad) is None
            mutations += 1
        trials += 1
    assert trials == 9075 and accepted+rejected == mutations == 4*trials
    return accepted, rejected, mutations


def dense_check():
    """Try every paired word at each example label on a dense set of inputs."""
    def keys(code):
        if code[0] == ".take":
            return {code[1]}.union(*(keys(child) for child in code[2].values()))
        if code[0] == ".put":
            return {code[1]} | keys(code[3])
        return set()

    found = set()
    trials = 0
    for code in labels():
        registers = sorted(keys(code))
        for inputs in product(((), (False, True), (True, False)), repeat=len(registers)):
            source = dict(zip(registers, inputs, strict=True))
            source["untouched"] = (True,)
            live = issue(code, source)
            z = number(live[1])
            found.add(z)
            for proposal in WORDS | {z}:
                expected = live if proposal == z else None
                assert reissue(code, source, proposal) == expected
                trials += 1
    assert WORDS <= found
    return len(WORDS), trials


if __name__ == "__main__":
    print("Extensions accepted, extensions rejected, mutations rejected", check())
    print("Paired words and representative trials", dense_check())
