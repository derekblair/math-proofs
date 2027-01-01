"""Check active columns, word pivots and signed independent-role tapes.

Run with python3 -B. Start with sorted, duplicate-free support rows.
Charge head comparisons and local cursor increments separately from pivot
arithmetic. The counts exclude sorting, physical reads and control.
"""
from collections import Counter
from itertools import product
from random import Random
from unittest.mock import patch

import check_cut_net as net
import check_cut_word_pivot as word
from check_bias_readback import adc
from check_cut_build import independent_reference, numeral
from check_cut_odd import screen, write
from check_cut_pivot import depth, scan as field_scan
from check_tiled import coefficients


def stream(n, rows, stats):
    """Fold heads from the right. Test every live head against the winner."""
    h, d = depth(n), len(rows)
    base, cells = 1 << h, 0

    def le(x, y):
        nonlocal cells
        assert 0 <= x < n and 0 <= y < n
        s, cost = adc(h, y, base-1-x, 1)
        cells += cost
        assert (s >= base) == (x <= y)
        return s >= base

    offsets = [0]*d
    fuel = sum(map(len, rows))
    ticks = 0
    for _ in range(fuel):
        before = cells
        winner, live = None, 0
        heads = [row[z] if z < len(row) else None
                 for row, z in zip(rows, offsets, strict=True)]
        for x in reversed(heads):
            if x is not None:
                live += 1
                if winner is None or le(x, winner):
                    winner = x
        if winner is None:
            break
        hits = []
        for i, x in enumerate(heads):
            if x is not None and le(x, winner):
                hits.append(i)
                assert x == winner and offsets[i] < len(rows[i]) <= n
                z, cost = adc(h, offsets[i], 0, 1)
                assert z == offsets[i]+1 <= len(rows[i])
                offsets[i] = z
                ticks += cost
                stats['carries'] += z == base
        assert hits and cells-before == (2*live-1)*h <= 2*d*h
        stats.update(active=1, hits=len(hits), shared=len(hits) > 1, comparisons=2*live-1)
        yield winner, hits
    assert offsets == list(map(len, rows)) and ticks == fuel*h
    stats.update(streams=1, empty_streams=fuel == 0, head_columns=cells,
                 cursor_columns=ticks, id_columns=cells+ticks)


def checked(n, rows, stats):
    expected = [(j, [i for i, row in enumerate(rows) if j in row])
                for j in sorted(set().union(*rows))]
    events = stream(n, rows, stats)
    for event, ref in zip(events, expected, strict=True):
        assert event == ref
        yield event


def census():
    stats = Counter()

    def case(n, rows):
        before = stats['head_columns']
        start = stats['id_columns']
        events = list(checked(n, list(map(sorted, rows)), stats))
        _, fee = field_scan(rows, 3, Counter())
        h = depth(n)
        assert stats['head_columns']-before <= 2*len(rows)*len(events)*h <= fee*h
        assert stats['id_columns']-start <= fee*h
        stats.update(reserve=fee*h, zero_width=h == 0)

    for d, n in product(range(4), range(5)):
        for mask in range(1 << (d*n)):
            case(n, [{j for j in range(n) if mask >> (i*n+j) & 1} for i in range(d)])
    rng = Random(182101)
    for width in (3, 4, 8, 16, 31):
        for n in (2**width-1, 2**width, 2**width+1):
            case(n, [set()] + [{0, n-1, rng.randrange(n), rng.randrange(n)} for _ in range(9)])
    assert stats['carries'] and stats['zero_width'] and stats['shared'] and stats['empty_streams']
    print('Sorted support streams', dict(stats), flush=True)


def scan(n, rows, w, stats):
    """Consume each hit list immediately. Only references inspect the union."""
    d = len(rows)
    before, start = stats['id_columns'], w.columns
    matrix = [[int(i == j) for j in range(d)] for i in range(d)]
    tape = []
    for j, hits in checked(n, rows, stats):
        v = [0]*d
        for k in reversed(hits):
            for i in range(d):
                v[i] = w.plus(matrix[i][k], v[i])
        pivot = next((i for i in range(d) if not w.zero(v[i])), None)
        if pivot is None:
            continue
        inv = w.reciprocal(v[pivot])
        norm = [w.times(x, inv) for x in matrix[pivot]]
        tape.append((pivot, j, norm))
        for i in range(d):
            for k in range(d):
                matrix[i][k] = w.minus(matrix[i][k], w.times(v[i], norm[k]))
    expected, fee = field_scan(rows, w.q, Counter())
    assert tape == expected
    assert stats['id_columns']-before <= fee*depth(n)
    assert w.columns-start <= fee*w.rate
    stats.update(pivots=len(tape), scan_columns=w.columns-start)
    return tape, fee


def factors(prepared, adj, s, t, q, b, stats):
    n, w = len(adj), word.Words(q, b)
    rows = [[j for j in prepared[x] if j in t] for x in sorted(s)]
    assert rows == [sorted(adj[x].intersection(t)) for x in sorted(s)]
    before = stats['id_columns']
    with patch.object(word, 'scan', lambda batch, words, counts: scan(n, batch, words, counts)):
        rank, left, basis, fee = word.factor(rows, t, w, stats)
    assert w.columns+stats['id_columns']-before <= fee*(w.rate+depth(n))
    return rank, [({x: numeral(b, c[i]) for x, c in zip(sorted(s), left, strict=True)},
                   {y: numeral(b, int(y in row)) for y in t}) for i, row in enumerate(basis)]


def signed(order, p, tensor):
    """Independent middles, distinct endpoints. Differentiate even at input zero."""
    n, stats = len(order), Counter()
    raw = [[] for _ in order]
    for i, x in enumerate(order):
        raw[x] = [y for j, y in enumerate(order) if i % 4 != j % 4]
    raw[0].extend(raw[0][:2])
    prepared = [sorted(set(row)) for row in raw]
    rows = [[1]*n for _ in range(p+2)]
    rows[0][0] = 0
    rows[1] = [-1]*n
    if n == 8:
        # Both directed root blocks are J-I. Each loses rank modulo three.
        rows[2][-1] = -1
    inputs = sum(rows, [])
    total, grad = independent_reference(raw, rows)
    pins = [x*g for x, g in zip(inputs, grad, strict=True)]
    assert total < 0 and grad[0] and pins[0] == 0
    radius = n**(p+2)
    qs = screen(depth(2*radius+1))[0]
    expected = [total]+grad+pins
    modulus, slots = 1, [0]*len(expected)
    for q in qs:
        # Route every compiler call through the streamed factor routine.
        with patch.object(net, 'strip', lambda *args: factors(prepared, *args)):
            tape = net.build(raw, order, p, q, tensor, stats)
        value, adj = tape.run(inputs, q)
        answers = [value]+adj+[x*g % q for x, g in zip(inputs, adj, strict=True)]
        assert answers == [z % q for z in expected]
        inv = pow(modulus, -1, q)
        for i, z in enumerate(answers):
            slots[i] += modulus*((z+radius-slots[i])*inv % q)
        modulus *= q
        assert slots == [(z+radius) % modulus for z in expected]
        stats.update(partials=len(adj), pins=len(adj))
    assert modulus > 2*radius and [z-radius for z in slots] == expected
    assert stats['blocks'] == len(qs)*2*(2**depth(n)-1)
    assert stats['columns'] == stats['scan_columns']+stats['replay_columns']
    if n == 8:
        assert stats['drops'] == 2
    else:
        assert stats['moments'] > 0
    write(Random(182102), 11, radius.bit_length(), [z-radius for z in slots[-len(pins):]], pins)
    print('Signed independent programs', dict(stats, n=n, p=p, total=total,
                                             negative_pins=sum(z < 0 for z in pins)), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    census()
    coefficients48 = coefficients()
    signed([2, 0, 1], 3, coefficients48)
    signed([3, 0, 5, 2, 6, 4, 7, 1], 4, coefficients48)
