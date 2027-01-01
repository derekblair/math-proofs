"""Run with python3 -B. One route for the entire signed collision sum.

The numbered doubled-host program runs once per leaf, reusing its code.
Compose leaf arguments and gradients algebraically outside that tape.
Measure trie nodes and adder columns separately, without Python overhead.
"""
from collections import Counter
from math import prod
from random import Random
from unittest.mock import patch

import check_cut_net as net
from check_cut_build import numeral, strip
from check_cut_odd import screen, write
from check_cut_padding import direct, leaves, padded
from check_cut_pivot import cuts, depth
from check_cut_quotient import reference
from check_cut_stream import scan
from check_cut_word_pivot import Words
from check_tiled import coefficients


def fetch(t, x, h):
    for _ in range(h):
        t = None if t is None else t[x % 2]
        x //= 2
    assert not x
    return t


def put(t, x, h, value):
    if not h:
        assert not x
        return value
    lo, hi = t or (None, None)
    if x % 2:
        return lo, put(hi, x//2, h-1, value)
    return put(lo, x//2, h-1, value), hi


def route(raw, order, stats):
    n = len(order)
    h, rows = depth(n), [sorted(set(row)) for row in raw]
    nodes, panels = h+1, {}

    def pack(xs, mask=None):
        keys, seen = [], None
        for x in reversed(xs):
            ok = mask is None or fetch(mask[1], x, h) is not None
            fresh = fetch(seen, x, h) is None
            stats['route'] += 2*nodes+1
            if ok and fresh:
                keys.append(x)
                seen = put(seen, x, h, True)
                stats['route'] += nodes
        return keys[::-1], seen

    for s, t in cuts(order, h):
        directory, mask = None, pack(t)
        for x in reversed(s):
            a = pack(rows[x], mask)
            assert a[0] == sorted(set(raw[x]).intersection(t))
            directory = put(directory, x, h, a)
            stats['route'] += nodes+1
        stats['route'] += 3*len(s)
        panels[tuple(s), tuple(t)] = directory
        stats['panels'] += 1
    stats['route_limit'] = h*((n+sum(map(len, raw)))*(3*nodes+1)+n*(nodes+1)+3*n)
    assert stats['route'] <= stats['route_limit']
    return panels


def factors(panels, adj, s, t, q, b, stats):
    n, w = len(adj), Words(q, b)
    h, directory = depth(n), panels[tuple(s), tuple(t)]
    reads = opens = 0
    start = stats['id_columns']

    def bit(x, j):
        nonlocal reads
        reads += 1
        return int(fetch(fetch(directory, x, h)[1], j, h) is not None)

    def batch(ids):
        nonlocal opens
        opens += len(ids)
        return scan(n, [fetch(directory, x, h)[0] for x in ids], w, stats)

    def tree(ids, d):
        fee = 0
        if d:
            mid = len(ids)//2
            a, left = tree(ids[:mid], d-1)
            c, right = tree(ids[mid:], d-1)
            ids, fee = sorted(a+c), left+right
        steps, bill = batch(ids)
        return sorted(ids[i] for i, _, _ in steps), fee+bill

    m = len(s)
    basis, fee = tree(sorted(s), depth(m))
    tape, final = batch(basis)
    k = len(basis)
    assert len(tape) == k and opens <= fee+final
    left, before = {}, w.columns
    for x in s:
        c = [0]*k
        for _, j, norm in tape:
            dot = 0
            for i in reversed(range(k)):
                dot = w.plus(w.times(c[i], bit(basis[i], j)), dot)
            err = w.minus(bit(x, j), dot)
            c = [w.plus(z, w.times(err, y)) for z, y in zip(c, norm, strict=True)]
        left[x] = c
    assert w.columns-before == m*k*(2*k*(w.mul+w.add)+w.add)
    banks = [({x: numeral(b, left[x][i]) for x in s},
              {y: numeral(b, bit(v, y)) for y in t}) for i, v in enumerate(basis)]
    assert reads == m*k*(k+1)+k*len(t)
    bill = fee+final+m*(k+k*(5*k+2))+(m+len(t))*k
    nodes = (opens+2*reads)*(h+1)
    ids = stats['id_columns']-start
    assert opens+reads <= bill and nodes <= bill*2*(h+1)
    assert w.columns+ids+nodes <= bill*(w.rate+h+2*(h+1))
    stats.update(blocks=1, opens=opens, probes=reads, nodes=nodes,
                 arithmetic=w.columns, replay_columns=w.columns-before,
                 limit=bill*(w.rate+h+2*(h+1)))
    # Dense rank and the former field implementation serve only as oracles.
    rank, expected = strip(adj, s, t, q, b, Counter())
    assert banks == expected
    return rank, banks


def evaluate(tape, q, anchor, rows, groups):
    n, p = len(rows[0]), len(rows)-2
    args = [row+[0]*n for row in rows[:2]]
    for group in groups:
        args.append([prod(rows[i][x] for i in group) for x in range(n)]+[0]*n)
    for _ in range(p-len(groups)):
        args.append([int(y == anchor) for y in range(2*n)])
    total, grad = tape.run(sum(args, []), q)
    out = grad[:n]+grad[2*n:3*n]+[0]*(p*n)
    for j, group in enumerate(groups, 2):
        for i in group:
            for x in range(n):
                other = prod(rows[k][x] for k in group if i != k)
                out[n*i+x] = grad[2*n*j+x]*other % q
    return [total]+out


def main():
    stats, n, p = Counter(), 5, 3
    raw = [[y for y in range(n) if y != x and (x, y) != (2, 3)] for x in range(n)]
    raw[1].extend([0, 3])
    order = [4, 1, 0, 3, 2]
    rows = [[1, -1, 1, 0, 1], [-1, 1, -1, 1, 1], [1, 1, 0, 1, -1],
            [1, -1, -1, 1, 1], [-1, 1, 1, 1, 1]]
    ext, anchor = padded(raw, order, p, stats)
    seq = order+[n+x for x in order]
    assert anchor == n
    panels = route(ext, seq, stats)
    total, grad, pins = reference(raw, rows, stats)
    assert total < 0 and all(grad[i] and not pins[i] for i in (3, 12))
    expected = [total]+grad+pins
    radius, tensor = n**(p+2), coefficients()
    qs = screen(depth(2*radius+1))[0]
    slots, modulus = [0]*len(expected), 1
    calls = list(leaves([(2,), (3,), (4,)]))
    for q in qs:
        with patch.object(net, 'strip', lambda *args: factors(panels, *args)):
            tape = net.build(ext, seq, p, q, tensor, stats)
        answers = [0]*(1+len(grad))
        for sign, groups in calls:
            leaf = evaluate(tape, q, anchor, rows, groups)
            value, derivatives = direct(raw, rows, groups)
            assert leaf == [z % q for z in [value]+derivatives]
            for i, z in enumerate(leaf):
                answers[i] = (answers[i]+sign*z) % q
            stats['calls'] += 1
        answers += [x*g % q for x, g in zip(sum(rows, []), answers[1:], strict=True)]
        assert answers == [z % q for z in expected]
        inv = pow(modulus, -1, q)
        for i, z in enumerate(answers):
            slots[i] += modulus*((z+radius-slots[i])*inv % q)
        modulus *= q
        assert slots == [(z+radius) % modulus for z in expected]
        print('Prime, instructions, cumulative calls', q, len(tape.ops), stats['calls'], flush=True)
    assert [z-radius for z in slots] == expected and modulus > 2*radius
    assert stats['blocks'] == stats['panels']*len(qs)
    assert stats['arithmetic'] == stats['scan_columns']+stats['replay_columns']
    write(Random(182103), 17, radius.bit_length(), [z-radius for z in slots[-len(pins):]], pins)
    print('Routed collision sum', dict(stats, total=total, partials=len(grad)), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
