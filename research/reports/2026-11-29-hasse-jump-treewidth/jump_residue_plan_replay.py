"""Check retained prime replies on exact counts of small interval-star lifts."""

from collections import Counter
from itertools import combinations
from math import comb, factorial, prod

from jump_arithmetic_replay import decode, join
from jump_prime_batch_replay import csize, line, sieve, signed
from jump_truth_table_replay import exact


def recover(k, anchors, sizes, transcript, stats):
    """Consume only the original questions and their small numerical replies."""
    rows = []
    for (p, ((vertices, _), deleted, _)), residue in transcript:
        assert 0 <= residue < p and len(deleted) == 2*anchors
        z = decode(k, anchors, sizes, p, vertices//2, residue, stats)
        rows.append((p, z))
    return join(rows, stats) // factorial(k)


def check(k, anchors, shift, items, primes, stats):
    questions = [line(p, anchors, shift, items) for p in primes]
    replies = []
    full = []
    for question in questions:
        p, ((vertices, _), _, _) = question
        n, count = exact(anchors, p, shift, items)
        assert 2*n == vertices
        assert count.bit_length() <= vertices*vertices+1
        full.append((question, count))
        replies.append((question, count % p))
        stats['nonzero replies'] += count % p != 0
        stats['queries'] += 1
        stats['largest exact answer in bits'] = max(stats['largest exact answer in bits'],
                                                    count.bit_length())
    assert csize(replies) <= 2*csize(questions)
    assert csize(replies + replies) <= 2*csize(questions + questions)
    stats['full transcript larger than twice questions'] += csize(full) > 2*csize(questions)
    stats['batches'] += 1
    sizes = [d for _, _, d in items]
    expected = (-1)**(k+1)*signed(anchors, shift, items)
    assert 0 <= expected < prod(primes) and expected % factorial(k) == 0
    answer = recover(k, anchors, sizes, replies, stats)
    assert answer == expected // factorial(k)
    assert recover(k, anchors, sizes, replies[::-1], stats) == answer
    return answer, tuple(r == 0 for _, r in replies)


def main():
    stats = Counter()
    assert csize([]) <= 2*csize([])
    # These item instances are controls for the reconstruction arithmetic.
    # Their common endpoints allow signed sums to be checked by binomial counts.
    for k in (2, 3):
        for anchors in (1, 2, 3):
            for r in range(1, 10):
                items = [(0, anchors, 1)]*r
                for shift in range(r+1):
                    target = (-1)**(k+1+shift)*comb(r, shift)
                    if target <= 0 or target % factorial(k):
                        continue
                    primes = [p for p in sieve(53) if p > max(anchors, shift+1+r)]
                    for ps in list(combinations(primes[:k+1], k)):
                        result, _ = check(k, anchors, shift, items, ps, stats)
                        assert result == target//factorial(k)
    a = check(2, 1, 1, [(0, 1, 1)]*2, (11, 13), stats)
    b = check(2, 1, 1, [(0, 1, 1)]*4, (11, 13), stats)
    assert a[1] == b[1] == (False, False) and (a[0], b[0]) == (1, 2)
    # No selected subset carries this shift across both cuts.
    assert check(2, 2, 1, [(1, 2, 1)], (5, 7), stats) == (0, (True, True))
    assert stats['full transcript larger than twice questions'] and stats['nonzero replies']
    print(dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    main()
