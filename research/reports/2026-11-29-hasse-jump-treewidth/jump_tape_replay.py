"""Finite controls for total digit recovery and untagged Boolean rows."""

from collections import Counter
from itertools import product
from math import comb, factorial, prod

from jump_bank_mail_replay import binary, questions
from jump_prime_batch_replay import csize, line
from jump_residue_plan_replay import recover
from jump_truth_table_replay import exact


def width(q):
    n = q[1][0][0]
    return n*n + 1


def schedule(qs):
    return [(q, [(i, j) for j in range(width(q))]) for i, q in enumerate(qs)]


def read(tape, plan):
    # Index only the cells the caller prepared. No lengths or tags from tape.
    def sample(i, j):
        try:
            return int(tape[i][j])
        except IndexError:
            return 0

    return [(q, [sample(i, j) for i, j in row]) for q, row in plan]


def residues(mail):
    # Fuse digit decoding with reduction before returning any natural leaf.
    reports = []
    for q, ds in mail:
        p = max(q[0], 1)
        a = sum(d << i for i, d in enumerate(ds))
        b = 0
        for d in reversed(ds):
            b = (2*b + d) % p
        assert b == a % p
        reports.append((q, b))
    return reports


class Surplus:
    """Simulate a long list without storing it. Any excess probe fails."""

    def __init__(self, prefix, limit):
        self.prefix = prefix
        self.limit = limit

    def __getitem__(self, i):
        assert 0 <= i < self.limit
        return self.prefix[i]


def compare(qs, counts, stats):
    plan = schedule(qs)
    Q = csize(qs)
    assert sum(len(row) for _, row in plan) <= Q
    correct = [[bool((a >> j) & 1) for j in range(width(q))]
               for q, a in zip(qs, counts, strict=True)]
    narrow = [list(map(bool, binary(a))) for a in counts]
    surplus = Surplus([Surplus(row, len(row)) for row in correct], len(qs))
    mail = read(correct, plan)
    assert read(surplus, plan) == read(narrow, plan) == mail
    assert residues(mail) == [(q, a % max(q[0], 1)) for q, a in zip(qs, counts)]
    tests = [[], correct, narrow, correct[:-1], correct[::-1], [[]]*len(qs),
             [[not b for b in row] for row in correct],
             [[True]*len(row) for row in correct],
             [row+[True]*41 for row in correct]+[[True]]*17]
    for tape in tests:
        got = read(tape, plan)
        assert csize(got) <= 4*Q
        expected = []
        for i, q in enumerate(qs):
            row = tape[i] if i < len(tape) else []
            expected.append((q, list(map(int, (row+[False]*width(q))[:width(q)]))))
        assert got == expected
        stats['tapes'] += 1
        stats['cells'] += sum(len(row) for _, row in got)
        stats['changed mail'] += got != mail
        yield residues(got)
    stats['batches'] += 1
    stats['occurrences'] += len(qs)


def small_orders(stats):
    pool = [pair for n in range(6) for pair in questions(n)]
    assert len(pool) == 408
    for batch in ([], pool[:1], pool, pool[::-1]+pool[:5]):
        qs = [(i % 17, target) for i, (target, _) in enumerate(batch)]
        counts = [count for _, count in batch]
        for _ in compare(qs, counts, stats):
            pass
    # Arbitrary natural digits, including tags 0 and 1 and a non-prime tag.
    for n in range(5):
        for ds in product((0, 1, 2, 17, 1025), repeat=n):
            rows = [((p, pool[0][0]), list(ds)) for p in (0, 1, 2, 7, 12)]
            residues(rows)
            stats['arbitrary digit rows'] += len(rows)


def arithmetic(stats):
    # Common endpoints give a direct binomial control on genuine replies.
    # Other tapes test only the dependence on each sampled residue.
    for k, K, r, shift, primes in [(2, 1, 2, 1, [11, 13]), (2, 2, 4, 1, [11, 13]),
                                  (3, 1, 4, 2, [11, 13, 17])]:
        items = [(0, K, 1)]*r
        qs = [line(p, K, shift, items) for p in primes]
        counts = [exact(K, p, shift, items)[1] for p in primes]
        sizes = [1]*r
        for i, replies in enumerate(compare(qs, counts, stats)):
            result = recover(k, K, sizes, replies, Counter())
            if i in (1, 2, 8):
                assert result == comb(r, shift)//factorial(k)
            else:
                assert 0 <= result <= (prod(primes)-1)//factorial(k)
            stats['quotients'] += 1
            stats['different quotient'] += result != comb(r, shift)//factorial(k)
    assert stats['different quotient'] and stats['changed mail']


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    for check in (small_orders, arithmetic):
        stats = Counter()
        check(stats)
        print(check.__name__, dict(sorted(stats.items())))
