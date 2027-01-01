"""Rebuild height-two questions from bare orders and compare complete replies.

Both counters receive only the orders. The check computes the deletion
parameters separately, and never removes vertices before counting.
"""

from collections import Counter
from itertools import permutations

from jump_hidden_pairs_replay import distance, minimum
from jump_modulator_replay import optima, orders
from jump_pair_stars_replay import hasse, paired, project
from jump_uniform_mail_replay import word


def ordinary(n, rel):
    return word(sum(all(pos[x] < pos[y] for x, y in rel)
                    for pos in permutations(range(n))))


def hidden(size, rel):
    jumps, count, _ = optima(size, rel)
    assert jumps == max(0, size // 2 - 1)
    return [int(bit) for bit in reversed(bin(count)[2:])]


def compare(batch, stats):
    questions = [(2*n, paired(n, hasse(n, rel))) for n, rel in batch]
    replies = [hidden(*q) for q in questions]
    assert replies == [ordinary(*q) for q in batch]
    for (n, rel), (size, arcs) in zip(batch, questions):
        assert size == 2*n and project(n, arcs) == rel
        delta = distance(n, hasse(n, rel))
        kappa = len(minimum(size, arcs, stats))
        assert delta <= kappa <= 2*delta
        stats['positive deletion'] += delta > 0
        stats['strict increase'] += kappa > delta
        stats['questions'] += 1
    stats['batches'] += 1
    return replies


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    totals = Counter()
    for size in range(6):
        group = [(size, order) for order in orders(size)]
        compare(group, totals)
    assert totals['questions'] == 4474
    print('cover lifts through five owners', dict(sorted(totals.items())))
    controls = Counter()
    expect = [[0, 1], [1], [0, 1, 1], [0, 1], [1]]
    assert compare([], controls) == []
    repeated = (2, set())
    result = compare([repeated, (0, set()), (3, set()), repeated,
                      (3, {(0, 1), (1, 2), (0, 2)})], controls)
    assert result == expect and result != result[::-1]
    assert result != [bits[::-1] for bits in result]
    print('empty, repeated and transitive controls', result)
    lower = (0, 1, 5)
    upper = (3, 4, 6)
    rel = {(0, 1), (3, 4)} | {(x, 2) for x in lower} | {(2, y) for y in upper}
    rel |= {(x, y) for x in lower for y in upper}
    sharp = Counter()
    compare([(7, rel)], sharp)
    assert distance(7, hasse(7, rel)) == 1 and sharp['strict increase'] == 1
    print('seven owners, ordinary distance 1, lifted distance 2', dict(sharp))
