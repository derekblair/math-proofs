"""Two independent five-way choices on a separated support. Run with python3 -B.

The short routes execute the resident selector and signed sweeps. Longer work
prefixes use synthetic writes for the interval test. The large staircase cases
use integer counts only.
"""
from collections import Counter
from itertools import permutations, product
from random import Random

from check_archive import c
from check_joint import literal
from check_local import visit
from check_rank_scale import scale
from check_rediscover import select
from check_resident import blocks, dirty, issues, layout, signed, trial
from check_selector_tape import tree
from check_wire import Tape, encode, unpack


def separate(raw, colors):
    if any(colors[x] != colors[y] for x, row in enumerate(raw) for y in row):
        return None
    parts = [[list(row) if colors[x] == b else []
              for x, row in enumerate(raw)] for b in range(2)]
    assert sum(len(row) for g in parts for row in g) == sum(map(len, raw))
    return parts


def exhaustive(stats, rng):
    for n in range(5):
        arcs = list(permutations(range(n), 2))
        for mask in range(1 << len(arcs)):
            raw = [[] for _ in range(n)]
            for j, (x, y) in enumerate(arcs):
                if mask >> j & 1:
                    raw[x].extend([y]*(1+j % 3))
            weights = [[rng.choice((-2, 0, 1, 3)) for _ in raw] for _ in range(3)]
            total, exact = literal(raw, range(n), weights)
            stats['hosts'] += 1
            for colors in product(range(2), repeat=n):
                parts = separate(raw, colors)
                crossing = sum(1 << j for j, (x, y) in enumerate(arcs) if colors[x] ^ colors[y])
                assert (parts is None) == bool(crossing & mask)
                stats['gates'] += 1
                if parts is None:
                    stats['fallback'] += 1
                    continue
                answers = [literal(g, range(n), weights) for g in parts]
                assert sum(a for a, _ in answers) == total
                stats.update(closed=1, both_live=all(any(g) for g in parts))
                for pin in product(range(len(weights)), range(n)):
                    b = colors[pin[1]]
                    assert answers[b][1][pin] == exact[pin]
                    assert answers[1-b][1][pin] == 0
                    stats.update(pins=1, negative=exact[pin] < 0)


def five(raw, weights):
    old, (u, v, w, mass), graph, *_ = select(raw, weights, Counter())
    i = issues(raw)
    route = 'ticket' if i <= min(u, v, w, mass) else old
    return route, raw, graph, w, mass


def call(plan, weights, data, stats):
    route, raw, graph, w, mass = plan
    n, k, d = len(raw), len(weights), c(len(raw))
    result = trial(tree(graph, tuple(range(n)), d), k, w, d, data, stats)
    if result is None:
        return None
    score, tape = result
    assert score == min(w, mass) and route != 'keyed'
    before = stats['admissions']
    signed(route, raw, graph, weights, tape, data, stats)
    if stats['admissions'] == before:
        return None
    return tape.data


def weave(tape, width, controls):
    """Only the first head writes. Both heads return to their starting cells."""
    y = width*len(controls)
    assert 2*y <= len(tape.data)
    before = tape.cost
    left, right = 0, y
    tape.cost += y  # Position the second head for this pass.
    for cbit in controls:
        tape.cost += 1
        for _ in range(width):
            x, z = tape.data[left], tape.data[right]
            tape.data[left] = z if cbit else x
            left += 1
            right += 1
            tape.cost += 6  # Read twice, select, write and move both heads.
    assert left == y and right == 2*y
    while left:
        left -= 1
        right -= 1
        tape.cost += 2
    assert right == y
    tape.cost += right
    assert tape.cost-before == 2*y+8*y+len(controls)
    image = tape.sample(y)
    assert tape.cost-before == 13*y+len(controls)
    return image


def masks(stats, rng):
    """Both signed words at every pin are nonzero and distinct."""
    for count, width in product(range(9), (2, 3, 4, 7, 8, 9, 16, 31, 64)):
        bias = 1 << (width-1)
        pairs = [(rng.randrange(1, bias), rng.randrange(bias+1, 2*bias))
                 for _ in range(count)]
        words = [tuple(encode(x, width) for x in rng.sample(pair, 2)) for pair in pairs]
        inputs = b''.join(pair[side] for side in range(2) for pair in words)
        for controls in product(range(2), repeat=count):
            expected = b''.join(ab[cbit] for ab, cbit in zip(words, controls, strict=True))
            cells = inputs+dirty(rng, rng.randrange(18))
            tape = Tape(cells)
            assert weave(tape, width, controls) == expected
            assert tape.data == expected+cells[len(expected):]
            stats.update(masks=1, words=count, bits=len(expected), moves=tape.cost,
                         exact_fit=len(cells) == len(inputs))
    assert stats['moves'] == 13*stats['bits']+stats['words']


def sequence(plans, colors, weights, original, stats):
    first = call(plans[0], weights, original, stats)
    if first is None:
        stats['first_short'] += 1
        return None
    if len(plans) == 1:
        stats['fallback_ok'] += 1
        return first
    width, _, _, y, _ = layout(weights)[2:]
    stats['subcall_position'] += 2*y
    second = call(plans[1], weights, first[y:], stats)
    if second is None:
        stats['second_short'] += 1
        return None
    tape = Tape(first[:y]+second)
    controls = colors*len(weights)
    image = weave(tape, width, controls)
    assert tape.data == image+second
    assert 2*y+tape.cost == 15*y+len(controls)
    stats.update(merged=1, merged_bits=y, controls=len(controls), merge_read=tape.cost)
    return tape.data


def delivery(stats, rng):
    complete = [[y for y in range(4) if x != y] for x in range(4)]
    chains = [[1, 1], [2], [], [4, 4], [5], []]
    both = [row[:] for row in complete]+[[4+y for y in row] for row in complete]
    for raw, colors, p in (
            ([], (), 1), ([[]], (1,), 1), (chains, (0, 0, 0, 1, 1, 1), 1),
            (chains, (0, 1, 1, 1, 1, 1), 1), (complete, (0,)*4, 1),
            (blocks(3, 1), (1,)*6, 1), (both, (0,)*4+(1,)*4, 1),
            (blocks(3, 1)+[[], []], (1,)*6+(0,)*2, 3),
            ([[2, 2], [3], [4], [5, 5], [], []], (0, 1)*3, 1)):
        n, k = len(raw), p+2
        weights = [[-2 if b else 2 for b in colors]]+[[1]*n for _ in range(k-1)]
        total, exact = literal(raw, range(n), weights)
        parts = separate(raw, colors)
        plans = [five(g, weights) for g in (parts or [raw])]
        _, _, width, _, _, y, port = layout(weights)
        need = max(port, y+port) if parts else port
        dirty_bits = dirty(rng, need+13)
        for length in sorted({0, max(0, port-1), port, max(0, need-1), need, need+13}):
            original = dirty_bits[:length]
            out = sequence(plans, colors, weights, original, stats)
            assert (out is not None) == (need <= length)
            if out is None:
                continue
            boundary = 2*y if parts else y
            assert len(out) == length and out[boundary:] == original[boundary:]
            values = [x-(1 << (width-1)) for x, in unpack(out[:y], (width,))]
            assert values == [exact[j, i] for j in range(k) for i in range(n)]
            stats.update(answers=1, final_exact=need == length, final_entries=len(values),
                         final_negative=sum(x < 0 for x in values),
                         cancelled=total == 0 and any(values))
    assert all(stats[x] for x in ('first_short', 'second_short', 'fallback_ok', 'merged',
                                  'signed_ticket', 'signed_mixed', 'signed_open', 'signed_walk',
                                  'final_negative', 'cancelled'))


def intervals(stats, rng):
    """Synthetic calls may change all cells through their working boundary."""
    for y, seed, left, right in product(range(7), repeat=4):
        a, b = max(y, left), max(y, right)
        x, z = max(a, seed), max(b, seed)
        need = max(x, y+z)
        end = max(a, y+b)
        assert end <= need
        original = dirty(rng, need+7)
        for length in sorted({0, x, max(0, need-1), need, need+7}):
            tape = Tape(original[:length])
            ok = tape.probe(x)
            if ok:
                tape.stamp(b'0'*a)
                suffix = Tape(tape.data[y:])
                ok = suffix.probe(z)
                if ok:
                    suffix.stamp(b'1'*b)
                    tape.data[y:] = suffix.data
                    image = weave(tape, 1, tuple(i % 2 for i in range(y)))
                    assert image == (b'01'*y)[:y]
                    assert tape.data[y:2*y] == b'1'*y
                    assert tape.data[end:] == original[end:length]
                    stats.update(overlap=a > y, left_larger=x > y+z, right_larger=x < y+z)
            assert ok == (length >= need)
            stats.update(trials=1, fits=ok)
    assert stats['left_larger'] and stats['right_larger'] and stats['overlap']


def stairs(s):
    return [[y for y in range(2*s) if x//4 % 2 != y//4 % 2 and
             (x//8 <= y//8 if x//4 % 2 == 0 else x//8 >= y//8)]
            for x in range(2*s)]


def families(stats, _rng):
    # Build small versions, preserving the order across each large block cut.
    for r, t in product((1, 2, 4), (1, 2, 4, 8)):
        s, n = 4*t, 16*r*t
        raw = [list(range((x//s+r) % (2*r)*s, ((x//s+r) % (2*r)+1)*s))
               for x in range(n//2)]
        for start in range(n//2, n, 2*s):
            raw.extend([start+y for y in row] for row in stairs(s))
        colors = (0,)*(n//2)+(1,)*(n//2)
        a, b = separate(raw, colors)
        assert issues(a) == n//2*(2*s+1)
        assert issues(b) == r*72*sum(j*j for j in range(1, t+1))
        first, second, whole = [visit(g, tuple(range(n)), c(n), 5, Counter())
                                for g in (a, b, raw)]
        assert first[3] == whole[3] == r and second[3] == 1
        power = sum(range(max(2, 5-c(t)), 6))
        assert first[0][5] == n//2*(1+(2*r+1)**5)
        assert second[0][5] == n//2*(1+3**power)
        assert whole[0][5] == first[0][5]+second[0][5]-n
        stats['built'] += 1
        if r >= 2:
            q = n//4
            order = tuple(x for j in (0, 2, 1, 3) for x in range(j*q, (j+1)*q))
            assert separate(raw, [int(order.index(x) >= n//2) for x in range(n)]) is None
            changed = visit(raw, order, c(n), 5, Counter())
            assert changed[3] == r
            four = sum(range(max(2, 4-c(t)), 5))
            assert changed[0][5] == n//2*max(1+3**power, (2*r+1)**5*(1+3**four))
            stats['reordered'] += 1
    raw = blocks(16, 4)+[[] for _ in range(128)]
    assert five(raw, [[1]*len(raw)]*3)[0] == 'keyed'
    stats['keyed_selection'] += 1

    for power in range(3, 35):
        r = 1 << power
        s = 8*r**3
        n, t = 4*r*s, s//4
        e = n*(6*r**3+1)
        squares = t*(t+1)*(2*t+1)//6
        quota = e*r+(n+1)*scale(r, 3)
        i, j = n//2*(2*s+1), r*72*squares
        u, v = (n+1)*(2*r+1)**2, (n+1)*(2*r*t+1)**2
        x, y = n//2*s*s, r*128*squares
        a, b = n//2*(1+(2*r+1)**5), n//2*(1+3**14)
        assert u < min(i, x, a)
        assert min(j, v, y, b) == (j if r == 8 else b)
        before = min(i+j, (n+1)*(2*r+2*r*t)**2, x+y, a+b-n)
        after = 2*(n+1)+e+min(i, u, x, a)+min(j, v, y, b)
        assert before > r*quota and after < before
        assert (after <= quota) == (r >= 32)
        assert after <= 2*(n+1)+e+i+b
        stats.update(arithmetic=1, within_quota=after <= quota)
        if power >= 23:
            changed = n//2*max(1+3**14, (2*r+1)**5*(1+3**9))
            assert 16*n*r**5 <= changed <= 3**14*n*r**5 < n*r**6
            assert r*quota < changed < min(i+j, (n+1)*(2*r+2*r*t)**2, x+y)
            stats['crossing_gap'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for run in (exhaustive, delivery, masks, intervals, families):
        totals = Counter()
        run(totals, Random(182870))
        print(run.__name__, dict(totals))
