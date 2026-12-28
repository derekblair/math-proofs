"""Replay the two serial matching guards on allocator tags and packed rows.

Only the oracle sees the original slot fields. The debit is separate from
the canonical writer and the typed trial continuation.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from random import Random

spec = spec_from_file_location("slot", Path(__file__).with_name("urm-slot-supply-audit.py"))
slot = module_from_spec(spec)
spec.loader.exec_module(slot)
producer = slot.producer
tag = producer.unary


def drain(src):
    p = 1
    while src:
        src.popleft()
        p += 3
    return p


def turn(stack):
    result, p = deque(), 1
    while stack:
        result.appendleft(stack.pop())
        p += 5
    return result, p


def fork(src):
    a, c, p = [], [], 1
    while src:
        x = src.popleft()
        a.append(x)
        c.append(x)
        p += 8
    x, l = turn(a)
    y, r = turn(c)
    return x, y, p+l+r


def word(n, src):
    stacks, copies, p = [[], [], []], [], 1
    for _ in range(n):
        x = src.popleft()
        for s in stacks:
            s.append(x)
        p += 10
    for s in stacks:
        t, fee = turn(s)
        p += fee
        copies.append(t)
    return (*copies, p)


def tap(a, c, tags):
    flags, one, idx, p = None, [], deque(), 2
    while a:
        x, y = a.popleft(), c.popleft()
        if flags is None:
            if tags.popleft():
                idx.appendleft(1)
            else:
                flags = x, y
                one.append(1)
                p += 14
                continue
        one.append(0)
        p += 14
    assert flags is not None and not c
    mask, fee = turn(one)
    return *flags, mask, idx, p+fee


def zip_pass(a, c, f, g):
    rev, p = [], 1
    while a:
        rev.append(f(a.popleft(), c.popleft()))
        p += 7+g
    assert not c
    mask, fee = turn(rev)
    return mask, p+fee


def skip(n, src):
    p = 1
    for _ in range(n):
        src.popleft()
        p += 4
    return p


def rank(w, i, bits):
    p = 1
    while i:
        assert i.popleft() == 1
        p += 3+skip(w, bits)
    out, a, c, fee = word(w, bits)
    return out, p+fee+drain(a)+drain(c)+drain(bits)


def run(b, m, w, bits, tags, take):
    kept, src, p = fork(bits)
    a, a1, a2, f = word(b, src)
    c, c1, c2, g = word(b, src)
    active, covered, mask, idx, h = tap(a, c, tags)
    p += f+g+h
    if take is None:
        l, r, j = fork(mask)
        clear = lambda bit, hit: bit & (1 ^ hit)
        new_a, k = zip_pass(a2, l, clear, 2)
        new_c, z = zip_pass(c2, r, clear, 2)
        p += j+k+z+2+drain(a1)+drain(c1)+drain(idx)+drain(src)
        return kept, (tuple(new_a), not active or covered, tuple(new_c)), p
    other, used, second, pos, fee = tap(a1, c1, tags)
    p += fee+skip(m*(2*w+1), src)
    l, r, fee = fork(src)
    u, j = rank(w, idx, l)
    v, k = rank(w, pos, r)
    p += fee+j+k+3
    bad = 0
    while u:
        bad |= u.popleft() ^ v.popleft()
        p += 8
    assert not v
    merged, j = zip_pass(mask, second, lambda a, b: a | b, 1)
    new_c, k = zip_pass(c2, merged, lambda bit, hit: bit | (take & hit), 2)
    p += j+k+6+drain(a2)
    ok = not take or not (covered or used or bad)
    return kept, (active and other, ok, tuple(new_c)), p


def check(row, b, x, y, totals):
    n, m, a, c, _, _, ranks = row
    w = max(7*b+1, b+n+m+1).bit_length()
    data = producer.keys.encode(b, row)[n+m+2:]
    size = len(data)
    setup = 18*size+50*b+11
    tail = slot.TAIL
    if y is None:
        tags = deque(tag(x)+tail)
        kept, result, p = run(b, m, w, deque(data), tags, None)
        clear = lambda bits: tuple(bit if i != x else 0 for i, bit in enumerate(bits))
        assert bytes(kept) == data and bytes(tags) == tail
        assert result == (clear(a), not a[x] or c[x], clear(c))
        assert p == setup+71*b+3*x+3*(size-2*b)+16 <= 80*size+27
        totals.update(forget=1, forget_work=p, forget_pass=result[1])
    else:
        addr = tag(x)+tag(y)
        first, second, p = fork(deque(addr))
        kept = deque(data)
        for take, tags in ((1, first), (0, second)):
            kept, result, fee = run(b, m, w, kept, tags, take)
            assert bytes(kept) == data and not tags
            expect = not take or (not c[x] and not c[y] and ranks[x] == ranks[y])
            assert result == (a[x] and a[y], expect,
                              tuple(bit or (take and i in (x, y)) for i, bit in enumerate(c)))
            test = 4*m*(2*w+1)+24*(b+m)*w+64*w+23+(x+y)*(w+4)
            assert fee == setup+68*b+test+17 <= 108*size+51
            p += fee
            totals.update(take_pass=take and expect, active=result[0])
        assert p == 18*len(addr)+3+2*fee <= 234*size+105
        totals.update(edge=1, edge_work=p, identical=x == y, rank_equal=ranks[x] == ranks[y])
    assert p <= 2*(123*(n+m+2+size)+6)
    totals.update(groups=1, work=p, payload=size)


def synthetic():
    totals = Counter()
    rng = Random(69197)
    for b in (1, 2, 3):
        for flags in product((0, 1), repeat=3*b):
            row = 0, 0, flags[:b], flags[b:2*b], (), (), flags[2*b:]
            for x, y in product(range(b), [None, *range(b)]):
                check(row, b, x, y, totals)
    for _ in range(1000):
        b = rng.randrange(1, 16)
        n, m = rng.randrange(6*b+1), rng.randrange(6*b+1)
        bits = lambda k: tuple(rng.randrange(2) for _ in range(k))
        ends = tuple((rng.randrange(b+n), rng.randrange(b+n)) for _ in range(m))
        ranks = tuple(rng.randrange(b+m+1) for _ in range(b+m))
        row = n, m, bits(b), bits(b), ends, bits(m), ranks
        x, y = rng.randrange(b), rng.randrange(b)
        check(row, b, x, None, totals)
        check(row, b, x, y, totals)
        totals["oversized"] += max(n, m) > 3*b
    print("Synthetic guard checks", totals)


def replay():
    totals = Counter()
    for _, unary, _, _, tree, tables in slot.supplied(Counter(), Counter()):
        rows = iter(tables)
        b = len(unary.live)

        def visit(node):
            op, children = node
            subs = [visit(child) for child in children]
            if op[0] in ("drop", "edge"):
                for rec in reversed(subs[0]):
                    bits = producer.frames.reference(rec)
                    row = producer.keys.decode(b, bits)
                    assert producer.keys.encode(b, row) == bits
                    check(row, b, op[1], op[2] if op[0] == "edge" else None, totals)
                totals["nodes"] += 1
            return next(rows)

        visit(tree)
        assert next(rows, None) is None
        totals["trees"] += 1
    assert totals["trees"] == 13 and totals["forget"] and totals["edge"]
    print("Matching guards on producer tables", totals)


if __name__ == "__main__":
    synthetic()
    replay()
