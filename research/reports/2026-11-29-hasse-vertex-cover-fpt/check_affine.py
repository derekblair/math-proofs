"""Independent bit-level tests of nested affine scans.

Use the Mul.next and Div.dispatch entry states. The signed wrapper is
outside these tests. Stop on consuming the failed dispatch. Counts and
integer products are used only to test the answer after execution.
"""
from collections import Counter
from functools import lru_cache
from math import factorial

from check_empty_clock import prices
from check_interpolation import dimensions
from check_lagrange import cost, positive
from check_step_witness import Witness, check_primitives
from check_flow import source

# Each tape is a tuple of (bit, length at row zero, difference per row).
W = 8 * 66283**3
START = ("start",)


def packed(x, w):
    runs = []
    while w:
        b = x & 1
        if x in (-1, 0):
            n = w
        else:
            t = ~x if b else x
            n = min(w, (t & -t).bit_length()-1)
        runs.append((b, n, 0))
        x >>= n
        w -= n
    return tuple(runs)


def seed(x, y, w):
    return packed(x, w)[::-1], packed(y, w), packed(0, w), (), (), ()


def column(div, pc, r):
    """Return label, reads and writes. Stack numbers are factor, operand,
    accumulator, saved, result and quotient in that order.
    """
    mode, *args = pc
    if mode == "start":
        if not r[0]:
            return None, (0,), ()
        e = r[0][0][0]
        return (("cmp", e, e, 1) if div else ("mul", e, 0, 0)), (0,), ()
    if mode == "restore":
        if not r[3]:
            return (("sub", args[1], *args) if args else START), (3,), ()
        return pc, (3, 4), ((1, r[3][0][0]), (2, r[4][0][0]))
    e, a, c = args
    if not r[1]:
        if mode == "cmp":
            q = a | c
            return ("restore", e, q), (1,), ((5, q),)
        return ("restore",), (1,), ()
    b, d = r[1][0][0], r[2][0][0]
    if mode == "cmp":
        carry, digit = (a if a != b else c), d
    else:
        carry, digit = divmod(a + (e & (b ^ (mode == "sub"))) + c, 2)
    return (mode, e, d, carry), (1, 2), ((3, b), (4, digit))


def band(div, pc, s, m, dense):
    j, reads, writes = column(div, pc, s)
    a, d = 1, 0
    # The one-step probe must also split its source uniformly.
    for k in reads:
        if s[k]:
            _, u, v = s[k][0]
            if (u == 1) != (u+m*v == 1):
                return None
    if pc == j and not dense:
        a, d = min((s[k][0][1:] for k in reads), key=lambda z: z[0])
    assert a > 0 and a + m*d > 0
    t = list(s)
    word = 1
    for k in reads:
        word *= 5
        if not s[k]:
            continue
        b, u, v = s[k][0]
        word += 1+b
        u, v = u-a, v-d
        if u == 0 == u+m*v:
            t[k] = s[k][1:]
        elif min(u, u+m*v) > 0:
            t[k] = ((b, u, v),) + s[k][1:]
        else:
            return None
    for k, b in writes:
        word = word*5 + 3+b
        if s[k] and s[k][0][0] == b:
            _, u, v = s[k][0]
            t[k] = ((b, u+a, v+d),) + s[k][1:]
        else:
            t[k] = ((b, a, d),) + s[k]
    return j, tuple(t), (word, a, d)


def row(div, s, m=0, dense=False):
    trace, pc = [], START
    while True:
        hit = band(div, pc, s, m, dense)
        if hit is None:
            return None
        pc, s, item = hit
        trace.append(item)
        if pc is None or pc == START:
            return s, trace


def at(s, i, fixed=True):
    return tuple(tuple((b, a+i*d, 0 if fixed else d) for b, a, d in t) for t in s)


def repeat(div, s, t):
    if not s[0] or s[0][0][1] <= 32:
        return None
    cap = s[0][0][1]
    line = []
    for src, dst in zip(s, t, strict=True):
        if len(src) != len(dst):
            return None
        runs = []
        for (b, a, _), (c, x, _) in zip(src, dst, strict=True):
            if b != c:
                return None
            runs.append((b, a, x-a))
            if x < a:
                cap = min(cap, (a-1)//(a-x))
        line.append(tuple(runs))
    if cap >= 3:
        for n in (cap, cap//2):
            hit = row(div, line, n-1)
            if hit is not None and hit[0] == at(line, 1, False):
                return at(line, n), hit[1], n
    return None


def run(div, w, x, y, dense=False):
    s = seed(x, y, w)
    tiles = []
    while True:
        t, bs = row(div, s, dense=dense)
        r = None if dense else repeat(div, s, t)
        last = not s[0]
        s, bs, n = r or (t, bs, 1)
        tiles.append((n, bs))
        if last:
            break
        assert len(tiles) < 100000
    return s, tiles


def expand(tiles):
    return [z for n, bs in tiles for i in range(n) for z, a, d in bs for _ in range(a+i*d)]


def counts(tiles):
    hist = Counter()
    for n, bs in tiles:
        for z, a, d in bs:
            assert min(a, a+(n-1)*d) > 0
            hist[z] += n*a + n*(n-1)//2*d
    return hist


def reference(w, x, y):
    """Literal multiplication from the older controller model."""
    m = Witness([])
    m.stacks[0] = [bool(x >> i & 1) for i in reversed(range(w))]
    m.stacks[1] = [bool(y >> i & 1) for i in reversed(range(w))]
    m.arithmetic(dict(enumerate(range(7))), True)
    return m.codes[3*(w+1):-(w+1)]


def dense_check():
    check_primitives()
    assert "a || g" in source("Divider") and "q && !b" in source("Divider")
    total = steps = 0
    for w in (2, 3, 8, 33, 34, 49, 80, 127):
        for div, x, y in ((False, -1, 1), (False, -3, -5), (False, 3, -3),
                          (True, 1, 1), (True, 0, 1), (True, (1<<w)-1, (1<<(w-1))-1)):
            s, tiles = run(div, w, x, y)
            target, raw = run(div, w, x, y, True)
            full = expand(raw)
            assert s == target and expand(tiles) == full and counts(tiles) == Counter(full)
            if div:
                assert s[5] == packed(x//y, w) and s[2] == packed(x % y, w)
            else:
                assert s[2] == packed(x*y, w) and full == reference(w, x, y)
            steps += len(full)
            total += 1
    return total, steps


@lru_cache(None)
def wide():
    rows = []
    for div, x, y in ((False, -1, 1), (False, -3, -5), (False, 49, -48), (True, 1, 1)):
        s, tiles = run(div, W, x, y)
        hist = counts(tiles)
        assert s == ((), packed(y, W), packed(0 if div else x*y, W), (), (),
                     packed(1, W) if div else ())
        assert sum(hist.values()) == W*((4 if div else 2)*W+(5 if div else 3))+1
        if x < 0:
            assert any(n > W//3 and any(d for _, _, d in bs) for n, bs in tiles)
        rows.append((div, x, y, hist))
    return rows


def checkpoints():
    """Predict two original stopping addresses from prior price formulas."""
    k, _, w = dimensions(0, 0)
    assert k == 49 and W == w
    index = prices(0)[0] - 94 - positive(k, w, 2)
    yield 0, index, 0, 1
    index += cost("lagSetupCost", k, w)
    numerator, denominator = 0, 1
    for i in range(2):
        index += 1 + cost("readRecordCost", i, w) + cost("oneWeightCost", w)
        p = q = 1
        for j in range(k):
            index += 2*j+5 + 3*min(i+1, j+1)+3 + 2
            if i == j:
                index += j+1
            else:
                p *= j+1
                q *= j-i
                index += cost("readPointCost", j, w) + cost("mulWeightCost", w)
        index += k+2 + cost("addTermCost", w)
        numerator, denominator = numerator*q+p*denominator, denominator*q
    assert denominator == -factorial(48)*factorial(47) and numerator == -1127*denominator
    yield 2, index, numerator, denominator


def predictions():
    for div, x, y, hist in wide():
        words = " ".join(f"{z}*{hist[z]}" for z in sorted(hist))
        yield f"Affine {'div' if div else 'mul'} {x} {y} steps {sum(hist.values())} words {words}."
    for i, index, _, _ in checkpoints():
        yield f"Affine paired records 49 terms {i} steps {index}."


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("literal checks", dense_check())
    print(*predictions(), sep="\n")
