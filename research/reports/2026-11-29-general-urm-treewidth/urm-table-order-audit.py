"""Check depth-first table schedules on ordered unary/binary trees.

The reference uses integer Plan callbacks and a right fold with put. The
scheduled evaluator decodes its inputs from a bit stack. A second replay
adds raw rows and a scratch table. Only file traffic is metered. Callbacks,
conversions, working registers and schedule generation are external.
"""
from collections import Counter
from functools import cache
from itertools import count, product


@cache
def shapes(n):
    if n == 1:
        return ((),)
    unary = [(t,) for t in shapes(n-1)]
    binary = [(l, r) for i in range(1, n-1)
              for l in shapes(i) for r in shapes(n-1-i)]
    return tuple(unary + binary)


def label(tree, ids):
    # Distinguish left from right even for identical shapes.
    return next(ids), tuple(label(t, ids) for t in tree)


def orders(tree):
    j, children = tree
    for scripts in product(*(orders(t) for t in children)):
        yield sum(scripts, ()) + ((j, len(children), False),)
        if len(children) == 2:
            yield scripts[1] + scripts[0] + ((j, 2, True),)


def schedule(tree):
    j, children = tree
    if not children:
        return 1, ((j, 0, False),)
    a, left = schedule(children[0])
    if len(children) == 1:
        return a, left + ((j, 1, False),)
    b, right = schedule(children[1])
    prefix = right + left if b > a else left + right
    return max(a, b) + (a == b), prefix + ((j, 2, b > a),)


def left_first(tree):
    j, children = tree
    for child in children:
        yield from left_first(child)
    yield j, len(children), False


def peak(script):
    height = top = 0
    for _, arity, _ in script:
        assert height >= arity
        height += 1-arity
        top = max(top, height)
    assert height == 1
    return top


def branch(mode, j, *keys):
    """Yield (key, score, signed multiplicity) in callback order."""
    if mode == "pruned" and j % 4 == 0:
        return []
    if not keys:
        if mode == "cancel":
            return [(1, -1, 1), (1, -2, 3), (1, -1, -1)]
        if mode == "comb":
            return [(j % 3, 0, -1)]
        return [(j % 3, -1, 1), ((j+1) % 3, -2, -1), (j % 3, -3, -1)]
    x, y = keys if len(keys) == 2 else (keys[0], 0)
    k = (x-y+j) % 3
    if mode == "comb":
        return [(k, 0, (-1)**x)]
    score = 0 if mode == "ties" else x-2*y
    return [(k, score, (-1)**(x+j)), ((k+1) % 3, score, -1)]


def bind(rows, callback):
    return [(k, w+a, z*b) for h, w, z in rows for k, a, b in callback(h)]


def put(table, row):
    k, w, z = row
    for i, (h, a, b) in enumerate(table):
        if k == h:
            best = max(w, a)
            table[i] = k, best, (z if w == best else 0) + (b if a == best else 0)
            return
    table.append(row)


def reference(tree, mode, expected):
    j, children = tree
    args = [reference(t, mode, expected) for t in children]
    if not args:
        raw = branch(mode, j)
    elif len(args) == 1:
        raw = bind(args[0], lambda x: branch(mode, j, x))
    else:
        raw = bind(args[0], lambda x: bind(args[1], lambda y: branch(mode, j, x, y)))
    table = []
    for row in reversed(raw):
        put(table, row)
    expected[j] = table
    return table


def fire(mode, j, args):
    for items in product(*args):
        for k, w, z in branch(mode, j, *(row[0] for row in items)):
            for _, a, b in items:
                w += a
                z *= b
            yield k, w, z


def collect(rows):
    # Preserve last-occurrence order even if a later row loses on score.
    buckets = {}
    for k, w, z in rows:
        buckets.setdefault(k, []).append((w, z))
        buckets[k] = buckets.pop(k)
    result = []
    for k in reversed(buckets):
        w = max(a for a, _ in buckets[k])
        result.append((k, w, sum(b for a, b in buckets[k] if a == w)))
    return result


def encode(table, width):
    # Three possible keys. Two count bits followed by up to three
    # 26-bit records. The signed fields use biased representations.
    assert len(table) <= 3 and width >= 2+26*len(table)
    bits = f"{len(table):02b}"
    for k, w, z in table:
        assert 0 <= k < 3 and -128 <= w < 128 and -32768 <= z < 32768
        bits += f"{k:02b}{w+128:08b}{z+32768:016b}"
    return bits.ljust(width, "0")


def decode(bits):
    n = int(bits[:2], 2)
    assert "1" not in bits[2+26*n:]
    return [(int(bits[i:i+2], 2), int(bits[i+2:i+10], 2)-128,
             int(bits[i+10:i+26], 2)-32768) for i in range(2, 2+26*n, 26)]


def replay(script, slots, mode, expected, width, suffix, stale, stats):
    live = list(reversed(suffix))
    free = ["1"]*stale
    top, fee = len(live), 0
    for j, arity, flip in script:
        args = []
        for _ in range(arity):
            bits = []
            for _ in range(width):
                assert len(live) > len(suffix)
                bit = live.pop()
                free.append(bit)
                bits.append(bit)
                fee += 2
            args.append(decode("".join(bits)))
        if not flip:
            args.reverse()
        table = collect(fire(mode, j, args))
        assert table == expected[j]
        if flip:
            stats["right_first"] += 1
            stats["swap_detected"] += table != collect(fire(mode, j, args[::-1]))
        stats["empty_frames"] += not table
        stats["zero_rows"] += sum(z == 0 for _, _, z in table)
        for bit in reversed(encode(table, width)):
            if free:
                free.pop()
            live.append(bit)
            top = max(top, len(live))
            fee += 2
    # Observe the terminal word without taking it off the stack.
    assert "".join(reversed(live)) == encode(expected[0], width) + suffix
    assert top == len(suffix) + slots*width
    assert len(live)+len(free) == max(top, len(suffix)+stale)
    assert fee == 2*(2*len(script)-1)*width
    stats.update(runs=1, work=fee, nodes=len(script))


class File:
    """Preallocated LIFO file with a frontier. Reads leave stale bits."""
    def __init__(self, cap, suffix=""):
        self.cells = list(reversed(suffix)) + ["1"]*(cap-len(suffix))
        self.base = self.pos = len(suffix)
        self.fee = 0

    def write(self, word):
        assert self.pos + len(word) <= len(self.cells)
        for bit in reversed(word):
            self.cells[self.pos] = bit
            self.pos += 1
            self.fee += 2

    def read(self, n):
        assert self.pos >= self.base+n
        out = []
        for _ in range(n):
            self.pos -= 1
            out.append(self.cells[self.pos])
            self.fee += 2
        return "".join(out)


def three_files(script, slots, mode, expected, suffix, stats):
    # At most two branches per pair of three keys, and three rows at a leaf.
    A, P, F = 18, 28, 84
    stack = File(len(suffix)+slots*F, suffix)
    raw, work = File(A*P), File(F)
    rows = 0
    for j, arity, flip in script:
        args = [decode(stack.read(F)) for _ in range(arity)]
        xs = list(fire(mode, j, args if flip else args[::-1]))
        saved = stack.cells[:stack.pos]
        stats["with_saved"] += len(saved) > len(suffix)
        stats["empty"] += not xs
        rows += len(xs)
        for row in xs:
            raw.write(encode([row], P))
        work.write(encode([], F))
        for i in reversed(range(len(xs))):
            row, = decode(raw.read(P))
            assert row == xs[i]
            table = decode(work.read(F))
            put(table, row)
            assert table == collect(xs[i:])
            work.write(encode(table, F))
        answer = decode(work.read(F))
        assert answer == expected[j] and raw.pos == work.pos == 0
        assert stack.cells[:stack.pos] == saved
        stack.write(encode(answer, F))
    assert decode(stack.read(F)) == expected[0]
    assert stack.pos == len(suffix) and stack.cells[:stack.pos] == list(reversed(suffix))
    d = len(script)
    assert stack.fee == 4*d*F and raw.fee == 4*rows*P and work.fee == 4*(rows+d)*F
    bill = stack.fee + raw.fee + work.fee
    assert bill <= 4*d*(A*P+(A+2)*F)
    assert sum(len(f.cells) for f in (stack, raw, work)) == len(suffix)+A*P+(slots+1)*F
    stats.update(runs=1, nodes=d, rows=rows, work=bill)


def small(extra):
    stats = Counter()
    fixtures = (("ordered", 80, "", 0), ("ties", 81, "1", 7),
                ("pruned", 87, "00101", 97), ("cancel", 93, "101"*34, 400))
    for n in range(1, 11):
        for shape in shapes(n):
            tree = label(shape, count())
            slots, script = schedule(tree)
            scripts = list(orders(tree))
            assert len(scripts) == 2**sum(a == 2 for _, a, _ in script)
            assert scripts[0] == tuple(left_first(tree))
            assert script in scripts and len(script) == n
            assert slots == min(map(peak, scripts)) == peak(script)
            assert 2**(slots-1) <= sum(a == 0 for _, a, _ in script)
            stats.update(shapes=1, orders=len(scripts), improved=slots < peak(scripts[0]))
            for mode, width, suffix, stale in fixtures:
                expected = {}
                reference(tree, mode, expected)
                replay(script, slots, mode, expected, width, suffix, stale, stats)
                three_files(script, slots, mode, expected, suffix, extra)
    assert stats["swap_detected"] and stats["empty_frames"] and stats["zero_rows"]
    print("Ordered shapes through ten nodes", stats)


def comb(extra):
    tree = ()
    for _ in range(192):
        tree = ((), tree)
    tree = label(tree, count())
    slots, script = schedule(tree)
    # The all-left-first postorder pushes every leaf before its first join.
    left = tuple(left_first(tree))
    assert slots == 2 and peak(left) == 193
    expected = {}
    reference(tree, "comb", expected)
    stats = Counter()
    for suffix in ("", "0100111", "101"*81):
        replay(script, slots, "comb", expected, 80, suffix, 17, stats)
        replay(left, 193, "comb", expected, 80, suffix, 17, stats)
        three_files(script, slots, "comb", expected, suffix, extra)
        three_files(left, 193, "comb", expected, suffix, extra)
    print("Right comb, 193 versus two slots", stats)


if __name__ == "__main__":
    extra = Counter()
    small(extra)
    comb(extra)
    print("Three preallocated files including final read", extra)
