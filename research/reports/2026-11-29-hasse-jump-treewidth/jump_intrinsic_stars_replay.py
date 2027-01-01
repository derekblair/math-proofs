"""Recover a deletion to uniformly directed Hasse stars from a bare order.

Check every deletion against a component search independent of the two
obstruction tests. Count permutations of the whole order and compare
with the minimum-jump counts of the height-two lifts. Rebuild the binary
transcript after erasing the supplied deletion lists.
"""

from collections import Counter
from itertools import permutations, product
from random import Random

from jump_modulator_replay import orders, subsets, optima
from jump_pair_stars_replay import geometry, hasse, paired, uniform
from jump_uniform_mail_replay import edges, lifted_bits, line, restore, send, word


def patterns(n, covers):
    return [(x, y, z, w) for x, y, z, w in product(range(n), repeat=4)
            if (x, y) in covers and (
                ((y, z) in covers and z == w) or
                ((z, y) in covers and (z, w) in covers and x != z and y != w))]


def pack(rows):
    chosen = []
    for row in rows:
        if not any(i in chosen for i in row):
            chosen = list(row) + chosen
    return chosen


def bare_count(n, order):
    return sum(all(t[i] < t[j] for i, j in order) for t in permutations(range(n)))


def check(n, order, stats, count):
    covers = hasse(n, order)
    rows = patterns(n, covers)
    chosen = pack(rows)
    selected = [i for i in range(n) if i in chosen]
    assert len(chosen) % 4 == 0 and len(set(chosen)) == len(selected)
    assert uniform(covers, selected)
    best = n
    for gone in subsets(range(n)):
        hits = all(any(i in gone for i in row) for row in rows)
        assert hits == uniform(covers, gone)
        stats['deletions'] += 1
        if hits:
            assert len(chosen) <= 4 * len(set(chosen).intersection(gone))
            best = min(best, len(gone))
            stats['valid'] += 1
    assert best <= len(selected) <= len(chosen) <= 4 * best
    lifted = paired(n, covers)
    doubled = {2 * i + b for i in selected for b in (0, 1)}
    forest, diameter = geometry(2 * n, lifted, doubled)
    assert forest and diameter <= 4 and len(doubled) <= 8 * best
    if count:
        best_jumps, ways, _ = optima(2 * n, lifted)
        assert best_jumps == max(0, n - 1) and ways == bare_count(n, order)
        stats['counts'] += 1
    stats['orders'] += 1
    stats['obstructions'] += len(rows)
    stats['packed rows'] += len(chosen) // 4
    stats['positive optimum'] += best > 0
    stats['factor four'] += best > 0 and len(selected) == 4 * best
    stats['maximum optimum'] = max(stats['maximum optimum'], best)
    return best, selected


def generated(n, rng):
    vertices = rng.sample(range(n), n)
    rel = {(x, y) for i, x in enumerate(vertices) for y in vertices[i + 1:]
           if rng.randrange(3) == 0}
    for k in vertices:
        rel.update({(x, y) for x, u in rel if u == k for v, y in rel if v == k})
    return rel


def controls():
    stats = Counter()
    # The two orientations can occur in separate components simultaneously.
    assert check(6, {(0, 1), (0, 2), (3, 5), (4, 5)}, stats, True) == (0, [])
    # Recomputing covers after deletion would incorrectly introduce 0 -> 2.
    chain = {(i, j) for i in range(4) for j in range(i + 1, 4)}
    assert uniform(hasse(4, chain), [1])
    assert not uniform(hasse(4, {(i, j) for i, j in chain if 1 not in (i, j)}), [1])
    # A path row repeats its final vertex. An alternating path attains the ratio.
    three = {(0, 1), (1, 2), (0, 2)}
    assert patterns(3, hasse(3, three)) == [(0, 1, 2, 2)]
    assert check(3, three, stats, True) == (1, [0, 1, 2])
    fork = {(0, 1), (2, 1), (2, 3)}
    assert check(4, fork, stats, True) == (1, list(range(4)))
    twice = fork | {(i + 4, j + 4) for i, j in fork}
    assert check(8, twice, stats, True) == (2, list(range(8)))
    # The same order with two different valid witnesses becomes one bare input.
    sample = line(3, 1, 1, [(0, 1, 2)])
    tag, (raw, _, optimum) = sample
    full = (tag, (raw, list(range(raw[0])), optimum))
    batch = [sample, line(2, 0, 0, []), full, sample, line(2, 1, 0, [(0, 1, 1)] * 3)]
    sent = [send(q)[1] for q in batch]
    assert sent[0] != sent[2] and sent[0][0] == sent[2][0]
    bare = [order for order, _ in sent]
    replies = [word(bare_count(n, edges(matrix))) for n, matrix in bare]
    assert restore(batch, replies) == [lifted_bits(q) for q in batch]
    assert replies == [word(3), word(1), word(3), word(3), word(6)]
    assert restore([], []) == []
    return stats, len(batch)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Re-run with assertions enabled')
    labelled = Counter()
    for n, expected in enumerate((1, 1, 3, 19, 219, 4231)):
        before = labelled['orders']
        for rel in orders(n):
            check(n, rel, labelled, True)
        assert labelled['orders'] - before == expected
    print('All labelled strict orders through five vertices', dict(labelled))
    extra, calls = controls()
    print('Controls', dict(extra), 'bare replies', calls)
    rng = Random(83196)
    seeded = Counter()
    for n in range(6, 10):
        for _ in range(32):
            check(n, generated(n, rng), seeded, False)
    print('Seeded orders on six to nine vertices', dict(seeded))
