"""Compare synthetic finite branch banks with exact polynomial recursion.

Compare compact and physically padded runs at each raw list, collected suffix
and root probe. Separately test one-hot dispatch and edge score patching.
The plans are supplied directly. No graph construction or timing is tested.
"""
from collections import Counter
from itertools import product
from random import Random


KEYS = (2, 0, 3)  # A nonmonotone two-bit code with one unused address.
STATS = Counter()
PAD = Counter()


def signed(x, width):
    bias = 1 << (width-1)
    return (x ^ bias) - bias


def adc(x, y, width, carry=0):
    value = 0
    for i in range(width):
        a, b = (x >> i) & 1, (y >> i) & 1
        value |= (a ^ b ^ carry) << i
        carry = (a & b) | (a & carry) | (b & carry)
    return value, carry


def wins(x, y, width):
    same_sign = x >> (width-1) == y >> (width-1)
    return same_sign == adc(x, ~y, width, 1)[1]


def words():
    for width in range(1, 8):
        mask = (1 << width)-1
        for x, y in product(range(mask+1), repeat=2):
            a, b = signed(x, width), signed(y, width)
            assert wins(x, y, width) == (a >= b)
            assert adc(x, ~y, width, 1)[1] & adc(y, ~x, width, 1)[1] == (x == y)
            assert adc(x, y, width)[0] == (a+b) % (mask+1)
            acc = x if y & 1 else 0
            for i in range(1, width):
                acc = adc(acc, x << i if y & (1 << i) else 0, width)[0]
            assert acc == (a*b) % (mask+1)
            STATS["word_pairs"] += 1


def exact(tree, expected):
    """Full integer products in forward child order. Group by last occurrence."""
    j, children, bank = tree
    args = [exact(t, expected) for t in children]
    raw = []
    for items in product(*args):
        for k, w, p in bank[tuple(row[0] for row in items)]:
            for _, a, q in items:
                w += a
                out = [0]*(len(p)+len(q)-1)
                for i, x in enumerate(p):
                    for h, y in enumerate(q):
                        out[i+h] += x*y
                p = tuple(out)
            raw.append((k, w, p))
    expected[j] = raw
    return grouped(raw)


def grouped(rows):
    table = []
    for key in dict.fromkeys(k for k, _, _ in reversed(rows)):
        best = max(w for k, w, _ in rows if k == key)
        ties = [p for k, w, p in rows if k == key and w == best]
        coeff = tuple(sum(p[i] for p in ties if i < len(p))
                      for i in range(max(map(len, ties))))
        table.append((key, best, coeff))
    return table


def padded(code, expected, encode, scale, width, cm, d, rank):
    """Three table slots and three branch slots. Process even inactive inputs."""
    zero = (0, 0, (0,)*(d+1))
    blank = (False, zero)

    def fill(rows):
        assert len(rows) <= 3
        return [(True, r) for r in rows] + [blank]*(3-len(rows))

    def select(x, inputs):
        a, b, c, e = inputs
        lo, hi = (b, e) if x & 1 else (a, c)
        return hi if x & 2 else lo

    def cell(x, y):
        active, (k, w, p) = x
        occupied, (h, a, q) = y
        same = k == h
        l, r = wins(w, a, width), wins(a, w, width)
        coeff = tuple((l*u+r*v) & cm for u, v in zip(p, q, strict=True))
        winner = (True, (h, w if l else a, coeff))
        head = y if not active else x if not occupied else winner if same else y
        return head, x if occupied and not same else blank

    stack = []
    for j, arity, flip, bank in code:
        # Address 1 aliases a valid key. Vacant operands read address zero.
        source = (0, KEYS[0], 2, 3)
        image = [[fill(bank.get((u, v)[:arity], [])) for v in source] for u in source]
        args = [stack.pop() for _ in range(arity)]
        if arity == 2 and not flip:
            args.reverse()
        raw = []
        for items in product(*args):
            i, k = ([x[1][0] for x in items] + [0, 0])[:2]
            stripe = select(i, [select(k, line) for line in image])
            for live, row in stripe:
                for on, child in reversed(items):
                    value = scale(row, child)
                    live = on and live
                    row = value if live else zero
                raw.append((live, row))
        assert len(raw) == 3**(arity+1)
        assert [p for active, p in raw if active] == list(map(encode, expected[j]))
        table = fill([])
        pos = len(expected[j])
        for slot in reversed(raw):
            pos -= slot[0]
            for i in range(3):
                table[i], slot = cell(slot, table[i])
            assert slot == blank
            assert table == fill(list(map(encode, grouped(expected[j][pos:]))))
        stack.append(table)
        assert len(stack) <= rank+1
        PAD.update(raw=len(raw), vacant=len(raw)-len(expected[j]), cells=3*len(raw),
                   products=arity*len(raw))
    final, = stack
    for key in range(4):
        got = None
        for active, row in reversed(final):
            hit = key == row[0]
            got = row if active and hit else got
            PAD["probe_cells"] += 1
        yield got


def check(tree, width, bits):
    expected = {}
    root = exact(tree, expected)
    d = len(expected)
    wm, cm = (1 << width)-1, (1 << bits)-1

    def encode(row):
        k, w, p = row
        assert abs(w) < 1 << (width-1) and len(p) <= d+1
        assert all(abs(x) < 1 << (bits-1) for x in p)
        return KEYS[k], w & wm, tuple(x & cm for x in p) + (0,)*(d+1-len(p))

    def schedule(t):
        j, children, bank = t
        parts = [schedule(child) for child in children]
        flip = len(parts) == 2 and parts[0][0] < parts[1][0]
        if flip:
            parts.reverse()
        rank = max((n+i for i, (n, _) in enumerate(parts)), default=0)
        dense = {tuple(KEYS[k] for k in keys): list(map(encode, rows))
                 for keys, rows in bank.items()}
        return rank, sum((code for _, code in parts), []) + [(j, len(parts), flip, dense)]

    def scale(row, child):
        k, w, p = row
        _, a, q = child
        coeff = []
        for i in range(d+1):
            acc = 0
            for h in range(i+1):
                acc = (acc + ((q[h]*p[i-h]) & cm)) & cm
            coeff.append(acc)
        return k, (w+a) & wm, tuple(coeff)

    rank, code = schedule(tree)
    stack = []
    for j, arity, flip, bank in code:
        args = [stack.pop() for _ in range(arity)]
        if not flip:
            args.reverse()
        raw = []
        for items in product(*args):
            for row in bank[tuple(item[0] for item in items)]:
                for child in reversed(items):
                    row = scale(row, child)
                raw.append(row)
        assert raw == list(map(encode, expected[j]))
        table = []
        for pos in reversed(range(len(raw))):
            k, w, p = raw[pos]
            for i, (h, a, q) in enumerate(table):
                if k == h:
                    if w == a:
                        table[i] = k, w, tuple((x+y) & cm for x, y in zip(p, q, strict=True))
                    elif wins(w, a, width):
                        table[i] = raw[pos]
                    break
            else:
                table.append(raw[pos])
            assert table == list(map(encode, grouped(expected[j][pos:])))
        stack.append(table)
        assert len(stack) <= rank+1
        STATS.update(nodes=1, right_first=flip, right_live=flip and bool(raw),
                     empty=not raw, insertions=len(raw))
    final, = stack
    probes = list(padded(code, expected, encode, scale, width, cm, d, rank))
    for key in range(4):
        got = next((r for r in final if r[0] == key), None)
        want = next((encode(r) for r in root if KEYS[r[0]] == key), None)
        assert probes[key] == got == want
        STATS.update(probes=1, absent=got is None, live_zero=got is not None and not any(got[2]))
    STATS["plans"] += 1


def fixtures():
    # The inner score 7+7 wraps at four bits, then adding -7 restores 7.
    # The degree-two dot product -6+14-7 also wraps before finishing at 1.
    l = (0, [], {(): [(0, -7, (1,))]})
    r = (1, [], {(): [(1, 7, (1, 2, 1))]})
    u = (2, [r], {(1,): [(1, 0, (1,))]})
    check((3, [l, u], {(0, 1): [(2, 7, (-7, 7, -6))]}), 4, 4)
    check((0, [], {(): [(0, -1, (1,)), (0, -2, (5,)), (0, -1, (-1,))]}), 4, 4)
    check((0, [], {(): []}), 2, 2)


def samples():
    rng = Random(19779)
    keys = range(len(KEYS))

    def build(n, start):
        children = []
        if n > 1:
            m = rng.randrange(1, n)
            children.append(build(m, start+1))
            if m < n-1:
                children.append(build(n-1-m, start+1+m))
        bank = {ks: [(rng.choice(keys), rng.randrange(-2, 3),
                      (rng.choice((-1, 1)), rng.choice((-1, 0, 1))))
                     for _ in range(rng.randrange(4))]
                for ks in product(keys, repeat=len(children))}
        return start, children, bank

    for n in range(1, 11):
        for _ in range(80):
            check(build(n, 0), 6, 28)


def templates():
    """Two slots give 23 kinds. Each edge fixture enables both local alternatives."""
    edges = list(product(range(2), repeat=4))
    kinds = ["leaf", "joinL", "joinR", "add0", "add1", "drop0", "drop1"] + edges

    def edge(kind, word):
        x, y, required, allowed = kind
        rows = []
        if not required:
            rows.append((x, 0, (1, 0)))
        if allowed:
            rows.append((y, word, (0, -1)))
        return rows + [None]*(3-len(rows))

    library = [edge(k, 1) if k in edges else [(i, 0, (1, 0)), None, None]
               for i, k in enumerate(kinds)]

    def dispatch(pins, patch, word):
        selected = library[0]
        for pin, image in reversed(list(zip(pins, library, strict=True))):
            selected = image if pin else selected
        adjusted = [None if row is None else (row[0], word if row[1] & 1 else 0, row[2])
                    for row in selected]
        return adjusted if patch else selected

    for i, k in enumerate(kinds):
        pins = [j == i for j in range(len(kinds))]
        assert dispatch(pins, False, 0) == library[i]
        PAD["plain"] += 1
        if k in edges:
            for width in range(1, 8):
                for v in range(-(1 << (width-1)), 1 << (width-1)):
                    word = v % (1 << width)
                    assert dispatch(pins, True, word) == edge(k, word)
                    assert signed(word, width) == v
                    PAD["weighted"] += 1


if __name__ == "__main__":
    words()
    fixtures()
    samples()
    templates()
    assert STATS["right_live"] and STATS["empty"] and STATS["live_zero"]
    assert PAD["raw"]-PAD["vacant"] == STATS["insertions"]
    print("Finite polynomial banks", STATS)
    print("Padded replay and template dispatch", PAD)
