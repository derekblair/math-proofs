"""Finite checks for the bounded binary writer at both counting interfaces."""

from collections import Counter
from itertools import combinations, product

from jump_bank_mail_replay import measure, questions
from jump_clause_replay import models


def write(a, width, stats):
    cells = []
    for i in range(width):
        place = 2**i
        q = a // place
        cells.append((place <= a, q % 2))
        # Comparison, division and remainder. This excludes the separate
        # cost of constructing powers, copying inputs and list operations.
        work = 2*(a.bit_length()+place.bit_length()+1)**2 + (q.bit_length()+3)**2
        assert work <= 3*(a.bit_length()+i+3)**2
    assert measure(cells)[0] <= 6*width+1
    digits = [bit for keep, bit in cells if keep]
    needed = a.bit_length()
    assert [i for i, (keep, _) in enumerate(cells) if keep] == list(range(min(width, needed)))
    reference = list(map(int, reversed(format(a, 'b')))) if a else []
    assert digits == reference[:width]
    value = sum(d*2**i for i, d in enumerate(digits))
    if width >= needed:
        assert value == a and (not digits or digits[-1] == 1)
        stats['sufficient'] += 1
    else:
        assert value == a % (2**width) < a
        stats['short'] += 1
    stats['cells'] += width
    stats['max bits'] = max(stats['max bits'], needed)
    return digits


def boundaries(stats):
    values = set(range(4096))
    for i in (16, 32, 64, 127, 255, 512, 1024, 2048):
        values.update([2**i-1, 2**i, 2**i+1, 2**i+2**(i//2)])
    for a in sorted(values):
        size = a.bit_length()
        for w in sorted({0, max(size-1, 0), size, size+1, size+5}):
            write(a, w, stats)
    stats['values'] = len(values)


def targets(stats):
    # Directly counted private-pair lifts. Supply only the vertex count
    # to the width program and retain the tagged question at the caller.
    data = [(q, a) for n in range(6) for q, a in questions(n)]
    tagged = [((i % 17, q), a) for i, (q, a) in enumerate(data)]
    for batch in ([], tagged, tagged[::-1]+tagged+[tagged[0]]):
        mail = []
        for q, a in batch:
            n = q[1][0][0]
            assert a.bit_length() <= n*n+1
            mail.append((q, write(a, n*n+1, stats)))
        assert [q for q, _ in mail] == [q for q, _ in batch]
        assert measure(mail)[0] <= 2*measure([q for q, _ in batch])[0]
        stats['occurrences'] += len(batch)
    stats['lifts'] = len(data)


def sources(stats):
    # Count assignments satisfying negative pair clauses and compare
    # against a direct clique count, including weights above n.
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for mask in product((False, True), repeat=len(pairs)):
            edges = {p for p, used in zip(pairs, mask) if used}
            rows = [((i, False), (j, False)) for i, j in pairs if (i, j) not in edges]
            for k in range(n+2):
                count = sum(models(n, k, rows).values())
                reference = sum(all(p in edges for p in combinations(group, 2))
                                for group in combinations(range(n), k))
                assert count == reference <= 2**n
                digits = write(count, n+1, stats)
                assert (not digits) == (reference == 0)
                stats['formulas'] += 1
                stats['zero'] += reference == 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    for check in (boundaries, targets, sources):
        result = Counter()
        check(result)
        print(check.__name__, dict(sorted(result.items())))
