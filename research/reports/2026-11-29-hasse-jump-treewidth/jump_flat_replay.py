"""Finite controls for a single decision list and truth-table substitution."""

from collections import Counter
from itertools import chain, product
from math import comb, factorial

from jump_bank_mail_replay import questions
from jump_prime_batch_replay import csize, line
from jump_residue_plan_replay import recover
from jump_tape_replay import read, residues, schedule, width
from jump_truth_table_replay import exact


class Probe:
    """Fail on a length request, repeat, gap or access beyond the layout."""

    def __init__(self, ys, total):
        self.ys = ys
        self.total = total
        self.cursor = 0

    def __getitem__(self, i):
        assert self.cursor == i < self.total
        self.cursor += 1
        return self.ys[i]

    def __len__(self):
        raise AssertionError("The caller cannot measure the supplied reply")


def restore(ns, ys, stats):
    y = Probe(ys, sum(ns))
    rows = []
    offset = 0
    for n in ns:
        row = []
        for j in range(n):
            try:
                row.append(y[offset+j])
            except IndexError:
                row.append(False)
        rows.append(row)
        offset += n
    assert y.cursor == y.total
    assert list(map(len, rows)) == list(ns)
    assert list(chain.from_iterable(rows)) == (ys+[False]*offset)[:offset]
    stats['sampled cells'] += offset
    stats['replies'] += 1
    return rows


def layouts(stats):
    for count in range(5):
        for ns in product(range(4), repeat=count):
            stats['shapes'] += 1
            for values in product((False, True), repeat=sum(ns)):
                bits = list(values)
                rows = restore(ns, bits, stats)
                assert restore(ns, bits+[True], stats) == rows
                for i, row in enumerate(rows):
                    l = sum(ns[:i])
                    assert row == bits[l:l+ns[i]]
                restore(ns, bits[:-1], stats)


def subqueries(p):
    """Combine by parity. A high zero needs no calls. Keep duplicate calls."""
    target, j = p
    n = target[0][0]
    if n and j >= n*n:
        return []
    return [p] if j % 2 else [p, (target, j+1), (target, j+1)]


def check(qs, counts, stats):
    Q = csize(qs)
    ns = [width(q) for q in qs]
    positions = [(q[1], j) for q in qs for j in range(width(q))]
    assert len(positions) == sum(ns) <= Q
    # Read the size of each instance once, then charge it on every occurrence.
    sizes = {id(q[1]): csize(q[1]) for q in qs}
    code = 1 + sum(sizes[id(target)] + j + 3 for target, j in positions)
    assert code <= Q*(2*Q+5)
    if len(positions) < 1000:
        assert code == csize(positions)
    stats['positions'] += len(positions)
    stats['batches'] += 1
    stats['occurrences'] += len(qs)
    counts_by_id = {id(q[1]): a for q, a in zip(qs, counts, strict=True)}

    def answer(p):
        return bool((counts_by_id[id(p[0])] >> p[1]) & 1)

    bits = list(map(answer, positions))
    assert csize(bits) <= 3*len(bits)+1
    rows = restore(ns, bits, stats)
    assert [sum(b << j for j, b in enumerate(row)) for row in rows] == counts
    # Test generic substitution by varying the number of subqueries per bit.
    nested = list(map(subqueries, positions))
    lengths = list(map(len, nested))
    stats['empty sublists'] += lengths.count(0)
    stats['triples'] += lengths.count(3)
    # The same code-size identity holds with empty rows and repetitions.
    costs = [[sizes[id(t)] + j + 2 for t, j in row] for row in nested]
    row_code = 1+sum(2+sum(n+1 for n in row) for row in costs)
    flat_code = 1+sum(n+1 for n in chain.from_iterable(costs))
    assert row_code == flat_code + 2*len(positions)
    if len(positions) < 1000:
        assert row_code == csize(nested)
        assert flat_code == csize(list(chain.from_iterable(nested)))
    flat = list(map(answer, chain.from_iterable(nested)))
    stats['subqueries'] += len(flat)
    for y in (flat, flat+[True]*100, flat[:-5], [], [not b for b in flat]):
        rebuilt = restore(lengths, y, stats)
        votes = [bool(sum(row) % 2) for row in rebuilt]
        if y is flat or len(y) > len(flat):
            assert votes == bits
        yield residues(read(restore(ns, votes, stats), schedule(qs)))


def orders(stats):
    pool = [pair for n in range(6) for pair in questions(n)]
    assert len(pool) == 408
    for batch in ([], pool[:1], pool[:10], pool[::-1]+pool[:7]):
        qs = [(i % 17, target) for i, (target, _) in enumerate(batch)]
        counts = [a for _, a in batch]
        expected = [(q, a % max(q[0], 1)) for q, a in zip(qs, counts, strict=True)]
        outcomes = list(check(qs, counts, stats))
        assert outcomes[0] == outcomes[1] == expected
        stats['changes'] += sum(o != expected for o in outcomes)
    assert stats['empty sublists'] and stats['changes']


def arithmetic(stats):
    for k, K, r, shift, primes in [(2, 1, 2, 1, [11, 13]), (2, 2, 4, 1, [11, 13]),
                                  (3, 1, 4, 2, [11, 13, 17])]:
        items = [(0, K, 1)]*r
        qs = [line(p, K, shift, items) for p in primes]
        counts = [exact(K, p, shift, items)[1] for p in primes]
        expected = comb(r, shift)//factorial(k)
        for i, reports in enumerate(check(qs, counts, stats)):
            value = recover(k, K, [1]*r, reports, Counter())
            if i <= 1:
                assert value == expected
            stats['quotients'] += 1
            stats['changes'] += value != expected
    assert stats['changes']


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    for test in (layouts, orders, arithmetic):
        totals = Counter()
        test(totals)
        print(test.__name__, dict(sorted(totals.items())))
