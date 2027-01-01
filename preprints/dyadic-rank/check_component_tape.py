"""Test linked components, grouped columns and resident trials on one tape.

Run with python3 -B. Count transfers, probes and adder columns separately.
Small admitted examples run the short signed writers. The keyed route is
tested only through selection. Staging and indexing use the earlier models.
"""
from collections import Counter
from random import Random

from check_archive import c
from check_component import census, check, components
from check_controller import wide
from check_direct import adc, before
from check_islands import five, separate, weave
from check_joint import literal
from check_peel import hosts
from check_peel_tape import transfer, writer
from check_resident import Resident, blocks, dirty, layout, scan
from check_selector_tape import tree
from check_sides import measure
from check_tickets import panel
from check_twins import augment
from check_wire import Tape, unpack


def store(raw, tape, stats):
    n, h = len(raw), len(raw).bit_length()
    tag, head = list(range(n)), list(range(n))
    link, size = [n]*n, [1]*n
    visits = writes = columns = 0
    for x, row in enumerate(raw):
        for y in row:
            visits += 1
            i, j = tag[x], tag[y]
            if i == j:
                continue
            if before(h, size[j], size[i]):
                i, j = j, i
            assert 0 < size[i] <= size[j]
            a = head[i]
            for k in reversed(range(size[i])):
                assert a < n and tag[a] == i
                tag[a] = j
                writes += 1
                if k:
                    a = link[a]
                else:
                    assert link[a] == n
                    link[a] = head[j]
            head[j], head[i] = head[i], n
            size[j], size[i] = adc(h, size[i], size[j]), 0
            assert size[j] <= n
            columns += 2*h
    ref = Counter()
    assert tag == components(raw, ref) and writes == ref['moves']
    assert columns == 2*h*ref['joins'] <= 2*h*visits
    assert visits == ref['arcs'] and n+writes <= n*h
    fields = [z for row in zip(tag, head, link, size, strict=True) for z in row]
    loaded = transfer(tape, fields, h)
    tags, heads, links, sizes = (loaded[i::4] for i in range(4))
    seen = set()
    for a, start in enumerate(heads):
        x = start
        for _ in range(sizes[a]):
            assert x < n and x not in seen and tags[x] == a
            seen.add(x)
            x = links[x]
        assert x == n
    assert len(seen) == n
    stats.update(images=1, visits=visits, writes=writes, columns=columns, image_bits=4*n*h)
    return tags


def scatter(tags, values, b, tape):
    bins = [0]*len(tags)
    for name, value in zip(tags, values, strict=True):
        bins[name] = adc(b, bins[name], value)
        assert bins[name] < 1 << b
    assert sum(bins) == sum(values)
    return transfer(tape, bins, b)


def panels(raw, tape, stats):
    n, h = len(raw), len(raw).bit_length()
    b = 2+3*h
    start = tape.cost
    tags = store(raw, tape, stats)
    _, out, inc = augment(raw, [False]*n)
    e = scatter(tags, list(map(len, out)), b, tape)
    left, right = panel(raw, True)[2:]
    batches = []
    for xs, ys in zip(inc, out, strict=True):
        l, r = len({left[x] for x in xs}), len({right[y] for y in ys})
        batches.append(l*r+len(xs)*r+len(ys)*l)
    t = scatter(tags, batches, b, tape)
    issues, degrees = census(raw, tags)
    assert all((t[i], e[i]) == (issues[i], degrees[i]) for i in range(n))
    assert tape.cost-start + 2*n*b == 6*4*n*h + 14*n*b
    stats.update(scatter_columns=2*n*b, panel_moves=tape.cost-start)
    return tags, e, t


def banks(stats, rng):
    def test(raw):
        n = len(raw)
        h = n.bit_length()
        need = max(4*n*h, n*(2+3*h))
        cells = dirty(rng, need+11)
        tape = Tape(cells)
        tags, _, _ = panels(raw, tape, stats)
        assert tape.data[need:] == cells[need:]
        return tags

    for limit, symmetric in ((4, False), (5, True)):
        for raw in hosts(limit, symmetric, rng):
            test(raw)
    # Equal-size merges. Vertex n-1 loses at every level.
    for k in range(1, 9):
        n = 1 << k
        raw = [[x-(1 << j) for j in range(k) if (x+1) % (2 << j) == 0] for x in range(n)]
        writes = stats['writes']
        assert test(raw) == (0,)*n
        assert stats['writes']-writes == k*n//2
        stats['balanced'] += 1


def read(raw, order, weights, tape, stats):
    """The resident row returns to the origin. No additional probe."""
    d, k = c(len(raw)), len(weights)
    nums, graph, _ = measure(raw, order, weights, stats, False)
    i, u, v, walks, mass = nums
    old, start = bytes(tape.data), tape.cost
    block = k*walks.bit_length()
    space = (d+1)*block
    root = scan(tree(graph, order, d), k, walks, tape)[k]
    assert root == min(walks, mass) and tape.head == 0
    assert tape.data[space:] == old[space:]
    assert tape.cost-start == (6+14*((1 << d)-1))*block
    score = min(i, u, v, root)
    assert score == min(nums) and score <= len(raw)**3
    stats.update(reads=1, scan_moves=tape.cost-start, clipped=walks < mass, zero=walks == 0)
    return score


def select(raw, order, weights, tape, stats):
    n, h = len(raw), len(raw).bit_length()
    b = 2+3*h
    y = layout(weights)[5]
    old = bytes(tape.data)
    ok = tape.probe(y)
    probe = 3*min(y, len(old))+1
    assert ok == (len(old) >= y) and tape.cost == probe and tape.data == old
    stats.update(probes=1, probe_moves=probe)
    if not ok:
        stats['early'] += 1
        return None
    assert max(4*n*h, n*b, n) <= y
    prior = stats['scan_moves']
    tags, e, t = panels(raw, tape, stats)
    best = read(raw, order, weights, tape, stats)
    choice, winner = (False,)*n, -1
    for j in range(h+1):
        column = []
        for a in tags:
            bound = wide(b, e[a], h+2, 3 << j)
            assert bound == e[a]*(3 << j) < 1 << b
            column.append(before(b, bound, t[a]))
        f = transfer(tape, column, 1)
        parts = separate(raw, f)
        assert parts is not None
        both = all(any(g) for g in parts)
        if both:
            candidate = n+1+sum(read(g, order, weights, tape, stats) for g in parts)
        else:
            candidate = read(raw, order, weights, tape, stats)
        assert max(candidate, best) < 1 << b
        stats.update(trials=1, live=both, live_ties=both and best == candidate,
                     test_columns=n*(2*b*(h+2)+b), bid_columns=b)
        if before(b, candidate, best):
            best, choice, winner = candidate, f, j
    _, cost, j, f = check(raw, order, weights, Counter())
    assert (best+n+1+sum(map(len, raw)), winner) == (cost, j)
    assert choice == ((False,)*n if f is None else f)
    assert tape.head == 0 and tape.peak <= y and tape.data[y:] == old[y:]
    moves = tape.cost-probe
    assert moves == 6*n*(4*h+2*b+h+1) + stats['scan_moves']-prior
    stats.update(selections=1, moves=moves, changed=tape.data != old, split=winner >= 0,
                 later=winner > 0, switch_bits=n*(h+1))
    return choice, separate(raw, choice) if winner >= 0 else [raw]


def clique_path(extra=0):
    clique = [[y for y in range(5) if x != y] for x in range(5)]
    return clique+[[6], [5, 7], [6, 8], [7]]+[[] for _ in range(extra)]


def trials(stats, rng):
    # A positive tie, a later threshold and random directed restrictions.
    tie = clique_path(10)
    assert select(tie, range(19), [[1]*19]*3, Resident(dirty(rng, 4096)), stats)[1] == [tie]
    assert stats['live_ties']
    for i in range(64):
        a, b = rng.randrange(9, 17), rng.randrange(6, 12)
        raw = [[y for y in range(a) if (x % 3 != y % 3 if i % 2 else x != y)]
               for x in range(a)]
        raw.extend([y for y in range(a, a+b) if x != y and rng.randrange(3)
                    for _ in range(rng.randint(1, 3))] for x in range(a, a+b))
        n = len(raw)
        weights = [[rng.choice((-2, 0, 1, 3)) for _ in raw] for _ in range(rng.randint(3, 6))]
        order = rng.sample(range(n), n)
        y = layout(weights)[5]
        select(raw, order, weights, Resident(dirty(rng, y+i % 2)), stats)
    keyed = blocks(16, 4)+[[] for _ in range(128)]
    weights = [[1]*len(keyed)]*3
    assert five(keyed, weights)[0] == 'keyed'
    assert select(keyed, range(len(keyed)), weights,
                  Resident(dirty(rng, layout(weights)[5])), stats)[1] == [keyed]
    assert stats['split'] and stats['later'] and stats['live_ties']
    assert stats['reads'] == stats['selections']+stats['trials']+stats['live']
    assert stats['moves'] == stats['panel_moves']+6*stats['switch_bits']+stats['scan_moves']


def run(raw, weights, original, stats, work):
    tape = Resident(original)
    plan = select(raw, range(len(raw)), weights, tape, stats)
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
    result = Tape(saved+second)
    assert result.data[:y] == saved and result.data[2*y:] == original[2*y:]
    if not ok:
        stats.update(second_refusal=1, dirty_second=result.data != original)
        return None
    weave(result, width, f*len(weights))
    assert result.data[y:] == second and result.cost == 13*y+len(weights)*len(f)
    stats.update(pair_answer=1, merge_moves=result.cost)
    return result.data


def delivery(stats, rng):
    work = Counter()
    for raw, p, split in (
            ([], 1, False), ([[]], 1, False), ([[1, 1], [2], []], 1, False),
            (blocks(3, 1), 1, False), ([[1, 2], [0, 2], [0, 1]], 1, False),
            (clique_path(), 1, True), (clique_path(), 2, True)):
        n, k = len(raw), p+2
        weights = [[-1 if x < 5 else 1 for x in range(n)]]+[[1]*n]*(k-1)
        exact = literal(raw, range(n), weights)[1]
        _, _, width, _, _, y, port = layout(weights)
        need = port+split*y
        cells = dirty(rng, need+13)
        for length in sorted({0, max(0, y-1), y, max(0, port-1), port,
                              max(0, need-1), need, need+13}):
            initial = cells[:length]
            out = run(raw, weights, initial, stats, work)
            assert (out is not None) == (need <= length)
            if out is None:
                continue
            end = (1+split)*y
            assert len(out) == length and out[end:] == initial[end:]
            values = [x-(1 << (width-1)) for x, in unpack(out[:y], (width,))]
            assert values == [exact[j, i] for j in range(k) for i in range(n)]
            stats.update(answers=1, exact_fit=need == length, pins=len(values),
                         negative=sum(x < 0 for x in values))
    stats['sweeps'] = work['sweeps']
    assert all(stats[key] for key in ('early', 'dirty_first', 'dirty_second', 'single_answer',
                                      'pair_answer', 'negative'))
    assert stats['probes'] == sum(stats[key] for key in
                                   ('early', 'first_refusal', 'second_refusal', 'answers'))
    assert stats['reads'] == stats['selections']+stats['trials']+stats['live']
    assert stats['moves'] == stats['panel_moves']+6*stats['switch_bits']+stats['scan_moves']


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for test in (banks, trials, delivery):
        totals = Counter()
        test(totals, Random(182892))
        print(test.__name__, dict(totals))
