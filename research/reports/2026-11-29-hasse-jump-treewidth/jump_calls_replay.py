"""Finite controls for composition through large natural leaves.

The two question transformations below are synthetic. The input counts
are computed on actual lifted orders. No unary expansion of a large leaf
is allocated.
"""

from collections import Counter
from itertools import chain, product
from math import factorial

from jump_bank_mail_replay import binary, measure, questions
from jump_flat_replay import restore


def expand(qs, emit, stats):
    rows = [emit(q) for q in qs]
    calls = list(chain.from_iterable(rows))
    # The caller recomputes the lengths. Discard the generated sublists.
    ns = [len(emit(q)) for q in qs]
    assert sum(ns) == len(calls)
    assert measure(ns)[0] == len(calls) + 2*len(qs) + 1
    stats['empty rows'] += ns.count(0)
    stats['triple rows'] += ns.count(3)
    return calls, ns


def transformed(q):
    target, j = q
    n = target[0][0]
    if j > n*n:  # The padded final positions give known zero answers.
        return []
    leaf = 1 << (64+j)
    assert leaf.bit_length() == 65+j
    return [(target, leaf)] * (1 if j % 2 else 3)


def recoded(q):
    target, leaf = q
    n, mat = target[0]
    j = leaf.bit_length()-65
    assert leaf == 1 << (64+j)
    if j >= factorial(n).bit_length():
        return []
    return [(mat, list(map(bool, binary(j))))] * (1 if j % 3 else 3)


def vote(rows):
    return [bool(sum(row) % 2) for row in rows]


def sample(target, count, stats):
    n, mat = target[0]
    qs = [(target, j) for j in range(n*n+3)] + [(target, 0)]
    # The supplied vertex order, deletion list and optimum are retained.
    assert measure(target)[0] <= 12*(n+1)**2
    for j in [0, n*n, n*n+1, n*n+2, 1 << 64, 1 << 4096]:
        clipped = min(j, n*n+1)
        assert (count >> j) & 1 == (count >> clipped) & 1
        assert measure((target, clipped))[0] <= 16*(n+1)**2
        stats['position tests'] += 1
        stats['clipped'] += j != clipped
    mid, ns = expand(qs, transformed, stats)
    last, ms = expand(mid, recoded, stats)
    assert measure(mid)[0] > 2**64
    assert measure(mid)[1] <= len(mid) + measure(target)[1] + 1
    for matrix, address in last:
        assert matrix == mat
        size, depth = measure((matrix, address))
        # A row and an address each use at most 3d+1 code units.
        assert size <= depth*(3*depth+2) + 1 + (3*depth+1) + 1
    expected = [bool((count >> j) & 1) for _, j in qs]
    answer = []
    for _, bits in last:
        j = sum(b << i for i, b in enumerate(bits))
        answer.append(bool((count >> j) & 1))
    for y in (answer, answer+[True]*11, answer[:-3], [], [not b for b in answer]):
        outer = vote(restore(ms, y, stats))
        got = vote(restore(ns, outer, stats))
        if len(y) >= len(answer) and y[:len(answer)] == answer:
            assert got == expected
            assert sum(v << i for i, v in enumerate(got[:-1])) == count
        stats['changed'] += got != expected
    stats['orders'] += 1
    stats['positions'] += len(qs)
    stats['intermediate calls'] += len(mid)
    stats['final calls'] += len(last)


def singleton():
    for n in range(257):
        q = 1 << n
        assert (q == 1) == (n == 0)
        assert q.bit_length() == n+1
        assert measure([q]) == (q+3, 1)
    for c, d in product(range(12), range(6)):
        k = c*(d+1)**d
        n = (d+1)*k
        assert c*(n+1)**d < 1 << n
    print("257 singleton queries, 72 polynomial comparisons")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    totals = Counter()
    for size in range(6):
        for data, optimum_count in questions(size):
            sample(data, optimum_count, totals)
    assert totals['orders'] == 408 and totals['changed'] and totals['empty rows']
    print("double substitution", dict(sorted(totals.items())))
    singleton()
