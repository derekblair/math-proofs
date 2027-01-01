"""Three overlapping columns and the live gate. Run with python3 -B.

Charge the physical front probe and the three exchanges. The small delivery
examples execute the resident selector and short signed writers. Labels,
logical storage and arithmetic retain the earlier Python models.
"""
from collections import Counter
from itertools import product
from random import Random

from check_archive import c
from check_islands import five, separate, weave
from check_joint import literal
from check_peel import colour, hosts
from check_resident import dirty, layout, signed, trial
from check_selector_tape import tree
from check_twins import augment, automatic
from check_wire import Tape, decode, encode, unpack


def transfer(tape, column, width):
    old, start = bytes(tape.data), tape.cost
    size = len(column)*width
    tape.stamp(b''.join(encode(int(x), width) for x in column))
    data = tape.sample(size)
    values = tuple(decode(data[i*width:(i+1)*width]) for i in range(len(column)))
    assert values == tuple(column)
    assert tape.data[size:] == old[size:] and tape.cost-start == 6*size
    return values


def front(raw, tape, stats):
    n, h = len(raw), len(raw).bit_length()
    space = n*h
    old = bytes(tape.data)
    ok = tape.probe(space)
    probe = 3*min(space, len(old))+1
    assert ok == (space <= len(old)) and tape.cost == probe and tape.data == old
    stats.update(probes=1, probe_cost=probe)
    if not ok:
        stats['early'] += 1
        return None

    names = automatic(augment(raw, [False]*n), Counter())[0]
    ids = transfer(tape, names, h)
    flags = transfer(tape, [all(ids[row[0]] == ids[y] for y in row[1:]) for row in raw], 1)
    f = transfer(tape, [not (flags[x] and all(flags[y] for y in row))
                        for x, row in enumerate(raw)], 1)
    assert f == colour(raw) and tape.data[space:] == old[space:]
    assert tape.cost == probe+6*space+12*n == 9*space+1+12*n <= (n+1)*(9*h+13)
    closed = all(f[x] == f[y] for x, row in enumerate(raw) for y in row)
    live = {f[x] for x, row in enumerate(raw) if row}
    both = closed and len(live) == 2
    parts = separate(raw, f)
    assert both == (parts is not None and all(any(g) for g in parts))
    if closed and not both:
        assert raw in parts
    stats.update(scans=1, changed=tape.data != old, transferred=space+2*n,
                 traffic=tape.cost-probe, exact_scan=len(old) == space,
                 pair=both, idle=closed and not both, crossing=not closed)
    return f, parts if both else [raw]


def panels(stats, rng):
    for limit, symmetric in ((4, False), (5, True)):
        for raw in hosts(limit, symmetric, rng):
            size = len(raw)*len(raw).bit_length()
            dirty_bits = dirty(rng, size+7)
            for length in sorted({0, max(0, size-1), size, size+7}):
                result = front(raw, Tape(dirty_bits[:length]), stats)
                assert (result is None) == (length < size)
            stats['hosts'] += 1
    assert stats['traffic'] == 6*stats['transferred']
    assert stats['pair'] and stats['idle'] and stats['crossing']


def bounds(stats, _rng):
    for n, p, m in product(range(257), range(1, 12), (1, 2, 127, 128)):
        k = 2+p
        y = k*n*(((n*m)**k).bit_length()+1)
        assert n <= n*n.bit_length() <= y
        stats['overlays'] += 1
    # Synthetic work boundaries include long keyed prefixes.
    for y, seed, first, second, pair in product(range(9), range(9), range(9), range(9), (0, 1)):
        a, b = max(y, first), max(y, second)
        request = max(a, seed, y+max(b, seed)) if pair else max(a, seed)
        end = max(a, y+b) if pair else a
        assert request == max(end, pair*y+seed)
        for length in {0, max(0, request-1), request, request+1}:
            fits = length >= max(a, seed) and (not pair or length-y >= max(b, seed))
            assert (request <= length) == fits
            stats.update(lengths=1, fits=fits, seed_extra=request > end)


def writer(plan, weights, data, work):
    route, raw, graph, w, mass = plan
    n, k, d = len(raw), len(weights), c(len(raw))
    original = bytes(data)
    result = trial(tree(graph, tuple(range(n)), d), k, w, d, original, work)
    if result is None:
        return False, original
    score, tape = result
    assert route != 'keyed' and score == min(w, mass)
    before = work['admissions']
    signed(route, raw, graph, weights, tape, original, work)
    return work['admissions'] > before, tape.data


def run(raw, weights, original, stats, work):
    tape = Tape(original)
    plan = front(raw, tape, stats)
    if plan is None:
        assert tape.data == original
        return None
    f, graphs = plan
    _, _, width, _, _, y, _ = layout(weights)
    ok, first = writer(five(graphs[0], weights), weights, tape.data, work)
    assert first[y:] == original[y:]
    if not ok:
        stats.update(first_refusal=1, dirty_first=first != original)
        return None
    if len(graphs) == 1:
        stats['single_answer'] += 1
        return first
    saved = bytes(first[:y])
    ok, second = writer(five(graphs[1], weights), weights, first[y:], work)
    tape = Tape(saved+second)
    assert tape.data[:y] == saved and tape.data[2*y:] == original[2*y:]
    if not ok:
        stats.update(second_refusal=1, dirty_second=second != original[y:])
        return None
    weave(tape, width, f*len(weights))
    assert tape.data[y:] == second
    stats['pair_answer'] += 1
    return tape.data


def delivery(stats, rng):
    # Monochrome, isolate-only first side, directed crossing, interleaved
    # star and triangle, then the same triangle with a directed chain.
    work = Counter()
    for raw, p, pair in (
            ([], 1, False), ([[]], 1, False),
            ([[2, 3, 4, 2]]*2+[[0, 1]]*3, 3, False),
            ([[], [2, 3], [1, 3], [1, 2]], 1, False),
            ([[1, 2], [2], [3], []], 1, False),
            ([[2, 4, 2], [3, 5], [0], [1, 5], [0], [1, 3]], 1, True),
            ([[2], [3, 5], [4, 4], [1, 5], [], [1, 3]], 1, True)):
        n, k = len(raw), 2+p
        weights = [[-1 if b else 2 for b in colour(raw)]]+[[1]*n]*(k-1)
        exact = literal(raw, range(n), weights)[1]
        _, _, width, _, _, y, port = layout(weights)
        space, need = n*n.bit_length(), port+pair*y
        cells = dirty(rng, need+13)
        for length in sorted({0, max(0, space-1), space, max(0, port-1), port,
                              max(0, need-1), need, need+13}):
            initial = cells[:length]
            out = run(raw, weights, initial, stats, work)
            assert (out is not None) == (need <= length)
            if out is None:
                continue
            end = (1+pair)*y
            assert len(out) == length and out[end:] == initial[end:]
            values = [x-(1 << (width-1)) for x, in unpack(out[:y], (width,))]
            assert values == [exact[j, i] for j in range(k) for i in range(n)]
            stats.update(answers=1, exact_fit=need == length, pins=len(values),
                         negative=sum(x < 0 for x in values))
    stats['sweeps'] = work['sweeps']
    assert all(stats[key] for key in ('early', 'dirty_first', 'dirty_second', 'single_answer',
                                      'pair_answer', 'negative', 'crossing'))
    assert stats['probes'] == sum(stats[key] for key in
                                   ('early', 'first_refusal', 'second_refusal', 'answers'))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for check in (panels, bounds, delivery):
        totals = Counter()
        check(totals, Random(182881))
        print(check.__name__, dict(totals))
